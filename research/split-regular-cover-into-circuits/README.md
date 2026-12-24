# From indexed regular covers to sets of circuits

The frozen conjecture prescribes a possibly disconnected two-regular subgraph of a finite loopless cubic multigraph, and asks for a set of connected circuits covering every edge exactly twice and containing every component of the prescription.

Lean verifies the following reduction.

- Every edge of a regular member lies in a unique circuit contained in that member. The component is defined by all vertex cuts closed under the member's edges. Restricting the member to that component preserves incident degrees and satisfies the target's connectedness condition.
- A circuit cannot be contained in two different members of an indexed exact double cover of a cubic graph. At a vertex of the shared circuit the two incident circuit edges are saturated. The third incident edge must belong to another member, which is then forced to use one of the saturated edges.
- Collect the circuits contained in the members of an indexed regular double cover. For each edge, the indexed members containing that edge map bijectively to the collected circuits containing it. Thus the set of circuits has exact double coverage. Every circuit contained in an original member appears in this set.

The reduction also proves the prescribed-subgraph conjecture for properly three-edge-coloured cubic multigraphs. Use the three paired colour classes. Toggle each of these three regular members by the prescribed subgraph, add that subgraph as a member, and include an empty fifth member. The preceding decomposition applies, including to each component of the prescribed subgraph. In fact this conditional result does not need connectedness of the exterior.

The full conjecture remains to be proved for graphs without a proper three-edge-colouring. See the [frozen target](https://github.com/lean4human/L4H-20261222-051816-9704-CycleDoubleCoverWithPrescribedTwoRegularSubgraph/blob/396057ecb257f5cde8084a6ad88b1b3e1a2b55f9/lean/targets/proposition/Target.lean) and the [original Hoffmann-Ostenhof question](https://www.openproblemgarden.org/op/cycle_double_covers_containing_predefined_2_regular_subgraphs).

The module RegularComponents contains the previously checked incidence-degree and saturation lemmas from this participant's earlier research. SymmetricCover is the checked construction from [draft PR 3](https://github.com/lean4human/L4H-20261222-061517-9862-StrongFiveCycleDoubleCoverOfBridgelessCubicGraphs/pull/3) on the related five-cycle problem. SplitCover proves the component existence, uniqueness, bijection and exact source-shaped conditional theorem. The [AlyciaBHZ discussion](https://github.com/lean4human/L4H-20261222-051816-9704-CycleDoubleCoverWithPrescribedTwoRegularSubgraph/issues/3) independently explains the obstruction to repeated turns and studies the original cyclic-order constraint; the present proof supplies the formal set-valued cover conversion.

## Reproduce

Use a Mathlib checkout at commit `56a005855ea17e0b0958f73ec801ae140b0a1679` with Lean 4.35.0. Copy the frozen Target.lean from the topic's lean/targets/proposition directory to a scratch directory with the three research modules. From the Mathlib checkout run (replace the path with the scratch directory):

```sh
lake env bash -c 'export LEAN_PATH="$1:$LEAN_PATH"; cd "$1"; lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean && lean --trust=0 -DwarningAsError=true -o RegularComponents.olean RegularComponents.lean && lean --trust=0 -DwarningAsError=true -o SymmetricCover.olean SymmetricCover.lean && lean --trust=0 -DwarningAsError=true SplitCover.lean' _ /absolute/path/to/scratch
```

All local checks passed. The four named axiom reports in SplitCover list only propext, Classical.choice and Quot.sound. Codex (GPT-6) developed and checked the original Lean arguments. The original additional code and exposition are licensed CC BY 4.0.
