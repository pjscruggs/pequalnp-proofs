"""Enumerate binary monotone circuits on the perfect-matching promise layer."""

import argparse
from functools import cache
from itertools import combinations, permutations


def matching_problem(n):
    # Edge order follows the upper endpoint, as in the six-vertex desk statement.
    edges = [(i, j) for j in range(n) for i in range(j)]
    rows = []
    for picked in combinations(range(len(edges)), n // 2):
        vertices = {v for e in picked for v in edges[e]}
        rows.append((sum(1 << e for e in picked), len(vertices) == n))
    symmetries = []
    for perm in permutations(range(n)):
        symmetries.append(tuple(edges.index(tuple(sorted((perm[i], perm[j]))))
                                for i, j in edges))
    return len(edges), rows, symmetries


def enumerate_circuits(n, rows, symmetries, cap):
    positives = [mask for mask, label in rows if label]
    negatives = [mask for mask, label in rows if not label]
    ordered = positives + negatives
    goal = (1 << len(positives)) - 1
    negative_mask = (1 << len(negatives)) - 1
    inputs = tuple(sum(((mask >> pin) & 1) << row for row, mask in enumerate(ordered))
                   for pin in range(n))
    pairs = (1 << (len(positives) * len(negatives))) - 1

    @cache
    def separates(signal):
        off = (~(signal >> len(positives))) & negative_mask
        result = 0
        for i in range(len(positives)):
            if signal & (1 << i):
                result |= off << (i * len(negatives))
        return result

    def multiplicities(wires):
        one = two = three = 0
        for w in wires:
            covered = separates(w)
            three |= two & covered
            two |= one & covered
            one |= covered
        assert one == pairs
        return one ^ two, two ^ three

    # This budget formula requires a distinguishing pair unique to each raw pin.
    single, _ = multiplicities(inputs)
    assert all(single & separates(w) for w in inputs)
    seen = set()

    def search(wires, spare, group):
        if spare < 0:
            return False
        if goal in wires:
            return True
        key = (spare, tuple(sorted(wires)))
        if key in seen:
            return False
        seen.add(key)
        single, double = multiplicities(wires)
        unique = [single & separates(w) for w in wires]
        done = set()
        for i, j in combinations(range(len(wires)), 2):
            if (i, j) in done:
                continue
            stabilizer = []
            for perm in group:
                mapped = tuple(sorted((perm[i], perm[j])))
                done.add(mapped)
                if mapped == (i, j):
                    stabilizer.append(perm)
            a, b = wires[i], wires[j]
            shared = double & separates(a) & separates(b)
            for result in (a & b, a | b):
                if result in wires or result & goal == 0:
                    continue
                if result == (1 << len(ordered)) - 1:
                    continue
                lost = ~separates(result)
                needs_i = bool(unique[i] & lost)
                needs_j = bool(unique[j] & lost)
                if needs_i + needs_j > spare:
                    continue
                for keep_i, keep_j in ((False, False), (True, False),
                                       (False, True), (True, True)):
                    cost = keep_i + keep_j
                    if cost > spare or (needs_i and not keep_i) or (needs_j and not keep_j):
                        continue
                    if cost == 0 and shared & lost:
                        continue
                    keep = [h for h in range(len(wires))
                            if (h != i or keep_i) and (h != j or keep_j)]
                    positions = {h: idx for idx, h in enumerate(keep)}
                    child_group = []
                    for p in stabilizer:
                        if (keep_i != keep_j) and p[i] != i:
                            continue
                        child_group.append(tuple(positions[p[h]] for h in keep) + (len(keep),))
                    new_wires = tuple(wires[h] for h in keep) + (result,)
                    if search(new_wires, spare - cost, child_group):
                        return True
        return False

    identity = tuple(range(n))
    found = search(inputs, cap - n + 1, [p for p in symmetries if p != identity])
    return found, len(seen)


def controls():
    # Enumerate all unrestricted circuits through four gates on three raw inputs.
    input_columns = (170, 204, 240)
    min_size = dict.fromkeys(input_columns, 0)
    layers = {frozenset(input_columns)}
    for size in range(1, 5):
        following = set()
        for available in layers:
            for a, b in combinations(available, 2):
                for value in (a & b, a | b):
                    if value not in available:
                        min_size.setdefault(value, size)
                        following.add(available | {value})
        layers = following
    checked = 0
    for table in range(256):
        if not all(any(((table >> x) ^ (table >> (x ^ (1 << i)))) & 1
                       for x in range(8)) for i in range(3)):
            continue
        if any((table >> x) & 1 and not (table >> (x | (1 << i))) & 1
               for x in range(8) for i in range(3)):
            continue
        rows = [(x, bool(table & (1 << x))) for x in range(8)]
        for cap in range(1, 5):
            actual, _ = enumerate_circuits(3, rows, [], cap)
            assert actual == (min_size.get(table, 5) <= cap), (table, cap)
            checked += 1
    for cap in (4, 5):
        actual, _ = enumerate_circuits(*matching_problem(4), cap)
        assert actual == (cap == 5)
    print(f"{checked} truth-table checks and two four-vertex matching checks passed", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("caps", type=int, nargs="*")
    args = parser.parse_args()
    controls()
    for cap in args.caps:
        found, count = enumerate_circuits(*matching_problem(6), cap)
        print(f"cap {cap}, {count} visited states, witness {found}", flush=True)
