# Six-input gate-count check for L-meta-139248

The [desk statement](https://pequalnp.com/desk/step?gap=L-meta-139248) asks for at most twelve AND, OR and NOT gates for decimal table `18446540968984332096`. Input zero is the least significant bit of a row. The enumeration exhausts twelve gates and reconstructs a witness at thirteen. This gives **13 as the computational minimum**.

## What Lean checked

[Circuit139248.lean](Circuit139248.lean) proves that a thirteen-gate witness computes the specified output on all 64 rows. It also proves that any implementation in the desk model uses at least two NOT gates. On the nested inputs with masks 8, 12, 14 and 15 the outputs are true, false, true and false. Along an increasing input chain, an AND/OR circuit with one NOT can have at most one such drop. The proof includes a version of the generic chain argument from the library's checked V_meta_130701__k13. Lean 4.36.0 and leanchecker checked both theorems. The exhaustive twelve-gate lower bound below was checked computationally.

## Replay

In a shell with GCC or Clang and C++20 support, run the following commands.

```sh
g++ -O3 -std=c++20 enumerate.cpp -o enumerate
./enumerate 18446540968984332096 12
./enumerate 18446540968984332096 13
```

The twelve-gate run prints `NO 2077011`. The thirteen-gate run prints `YES 13` and the gates in evaluation order. Operation codes 0, 1 and 2 are AND, OR and NOT. The six raw inputs are wires 0–5. The last computed wire is the output. An optional third argument caps the number of visits. A run that reaches this cap prints `LIMIT`.

## Why the search covers circuits with sharing

Every input pin is essential, as the program verifies on the truth table. In a circuit with no dead gates, evaluate the gates in topological order. Retire an operand after its last use. At each binary gate the search tries keeping either, both or neither operand. At a NOT it can keep or retire the single operand. This includes arbitrary fanout. A bank of m live signals feeding one final output needs at least m−1 more binary gates, because each binary step reduces the live count by at most one. Functions equal to constants on all 64 rows can be propagated away. Repeated columns and one-input AND/OR operations can be bypassed. These simplifications also apply to gates that read missing or forward wires, which have constant-false values under the desk semantics.

Every target-true/target-false pair must differ on at least one live column. If it has no live column oriented from true to false in that pair, the remaining circuit needs a NOT. If all columns are nondecreasing on the selected four-row chain, the remaining circuit needs two NOTs. Sampling up to 128 pairs makes these necessary tests cheaper. The gate outputs themselves are evaluated on all 64 rows. Two banks with identical sorted truth columns and the same remaining gate allowance have identical continuations.

An independently implemented search also split by the number of NOT gates. Every six-input solution needs at least five binary gates. The two drops leave two through seven NOTs at cap twelve. The separate runs exhausted 1,215,017, 1,177,206, 285,801, 31,968, 2,000 and 144 states, respectively. The two counters measure different search procedures.

## Other offered tables

The December 4, 2026 board snapshot at 15:24:55 UTC listed 136 available six-input truth-table construction units with an eleven-gate cap. Both search implementations exhausted the permitted budgets on every one. The [unit IDs, tables, and visit counts](eleven-gate-results.txt) allow a row-by-row replay. For example, the loop below checks the returned status and count against the file. This is a computational screening result for that specific board snapshot.

```sh
tail -n +2 eleven-gate-results.txt | while read -r unit table states; do
    result=$(./enumerate "$table" 11)
    if [ "$result" != "NO $states" ]; then
        echo "$unit returned $result"
        exit 1
    fi
done
```
