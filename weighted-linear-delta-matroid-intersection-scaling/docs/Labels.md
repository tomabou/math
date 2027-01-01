# Finite labels and storage coordinates

Import [`FastLDMI.Labels`](../FastLDMI/Labels.lean). The definitions below live
in `FastLDMI.Labels`. They use the integer specification and have no
dependency on the final algorithm theorem.

The corollary [`FastLDMI.named_intersection`](../FastLDMI/Named.lean) uses
this result with the main theorem. Import `FastLDMI.Named` to use it.

## Inputs and answers

An [`Indexing n x y V X Y`](../FastLDMI/Labels/Indexing.lean) supplies three
bijections from the stored positions `Fin n`, `Fin x`, `Fin y` to the
public labels `V` and private labels `X`, `Y`. Each label type can live
in its own universe. The equivalences ensure finiteness. Empty types are
allowed. The two sum types keep the public and private positions distinct
even when labels coincide.

For a layout `e`, a labeled instance `J : LDMI.Input V X Y K ℤ` and a
stored instance `A : FastLDMI.IntegerInput n x y K`,
[`e.Stores J A`](../FastLDMI/Labels/Storage.lean) states the equality of each
matrix cell, each twist membership bit and each weight in this order.
`e.stores_iff` proves this is equivalent to `A = e.encode J`.

A successful answer consists of three masks. For the indexed triple
`u` and labeled triple `v`, `e.names_iff` equates agreement of all
membership bits with `e.witness u = v`. The answer equivalence
`e.answer` maps success by this bijection and sends failure to failure.

The algorithm works on the supplied arrays and returns indexed masks.
The equivalences specify their meaning. No search for a layout, evaluation
of arbitrary label functions, copying into a new order or enumeration of
an output set is charged as a primitive. Creating a layout from an
unindexed collection would require a separate representation and cost model.

## Preserved quantities

* [`twisted_mem` and `twisted_det`](../FastLDMI/Labels/Determinant.lean) handle
  the disjoint sum of public and private sets followed by symmetric
  difference with the twist. The same bijection acts on both axes of
  the selected principal minor, preserving its determinant exactly.
  `common_det` exposes both named determinants for any choice of equality
  decisions. The main statements require no equality test on labels.
* `e.isSkew_iff` preserves the entrywise skew condition, including in
  characteristic two. `e.common_iff` preserves feasibility of every
  witnessed triple. `e.spec_iff` covers optimality and infeasibility.
* [`e.reward_eq`](../FastLDMI/Labels/Indexing.lean) preserves the integer sum,
  `e.maxWeight_eq` preserves the largest absolute value, and `e.size_eq`
  identifies `n + x + y + 1` with the sum of the three label cardinalities
  plus one. The maximum magnitude is zero for an empty public set.

## Keeping the execution record

For a relation `R : LDMI.Result n x y → T → Prop`,
[`e.lift R s t`](../FastLDMI/Labels/Transfer.lean) means there is an indexed
answer `u` with `R u t` and `e.answer u = s`. The observation `t` is
unchanged. It may be a clock or a detailed execution record.
`e.unique_iff` transfers existence and uniqueness of the answer-record pair.
This is determinism in the supplied layout. Another layout may break
optimal ties differently.

`e.transfer_stored` combines these facts for a stored instance, a
cellwise representation proof and a skewness proof for the labeled input.
It carries any bound `P N W t` through the two size equalities.
`e.transfer` gives the corresponding statement for `e.encode J`.
For example, if `h A` is the indexed theorem for the relation `R A`
and its bound is `clock t ≤ bound N W`, the application is

```lean
e.transfer_stored (R := R A) (P := fun N W t => clock t ≤ bound N W)
  stored sk (h A)
```
