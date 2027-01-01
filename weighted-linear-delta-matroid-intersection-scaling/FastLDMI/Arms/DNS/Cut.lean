import FastLDMI.Arms.DNS.Invoice
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Split the current node and delete its smaller child from the index -/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}
variable [Fintype V] [DecidableEq K]

structure Fork (V K : Type) where
  left : List V
  right : List V
  column : V → K
  root : Seg V

def cut (B : Matrix V V K) (mate : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (T : Seg V) : Measured (Fork V K) :=
  let a := doubled B mate (l.headD v) l k 1 T
  let m := ordered l a.result.2
  let f := factor B m.result.1 m.result.2
  let t := Seg.trim B xs m.result.1 a.result.1
  ⟨⟨m.result.1,m.result.2,f.result,t.result⟩,a.time+m.time+f.time+t.time+
    steps [.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.jump,
      .read,.read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.read,
      .read,.write,.write,.write,.write,.write]⟩

structure Cut (d : Axis V) (h : V → V) (B : Matrix V V K) (s : Finset V)
    (xs : List V) (k : ℕ) (T : Seg V) (c : Measured (Fork V K)) : Prop where
  left : order d c.result.left.toFinset = c.result.left
  right : order d c.result.right.toFinset = c.result.right
  first : Clean h B c.result.left.toFinset
  second : Clean h B c.result.right.toFinset
  active : c.result.left.toFinset.Nonempty
  size : c.result.left.toFinset.card ≤ c.result.right.toFinset.card
  decomp : c.result.left.toFinset ∪ c.result.right.toFinset = s
  normalized : ∃ g, Cross B c.result.left.toFinset c.result.right.toFinset c.result.column g ∧
    ∃ j ∈ c.result.right.toFinset, g j ≠ 0
  index : Index B xs k c.result.right.toFinset c.result.root
  time : c.time+reserve xs k c.result.root ≤
    reserve xs k T+rate k*xs.length*c.result.left.toFinset.card

omit [Fintype V] [DecidableEq K] in
theorem order_head (d : Axis V) (v : V) (h : 0 < s.card) :
    (order d s).headD v ∈ s := by
  rw [← mem_order (d := d)]
  have y := length_order d s
  cases k : order d s with
  | nil => rw [k,List.length_nil] at y;omega
  | cons => exact List.mem_cons_self

theorem cut_ok (d : Axis V) (v : V) (u : Partners h s mate) (w : Clean h B s)
    (p : 2 < s.card) (g : Index B xs k s T) :
    Cut d h B s xs k T (cut B mate xs k v (order d s) T) := by
  let l := order d s
  let a := doubled B mate (l.headD v) l k 1 T
  let m := (ordered l a.result.2).result
  have y : ChosenSide h B xs k s 1 T a := doubled_ok u w.whole w.alt
    (order_head d v (by omega : 0 < s.card)) g (order_set d s) (order_nodup _ _)
    (w.side d p) (by decide) (by simpa using g.card)
    (fun t q => by have := card_pos.mpr q.nonempty;omega)
  have b : Layout d h B s a.result.2.toFinset m := layout w.alt w.whole d y.side
  obtain ⟨f,r,q⟩ := b.cross
  obtain ⟨z,n,t⟩ := b.ready y.index
  have second : Clean h B m.2.toFinset := by
    rw [b.rest]
    exact w.restrict sdiff_subset (w.whole.diff b.side.whole)
  refine ⟨b.first,b.second,w.restrict b.side.proper.1 b.side.whole,second,b.side.nonempty,
    b.size,b.decomp,factor_ok q b.second_nonempty rfl rfl,z,?_⟩
  have j := ordered_time l a.result.2
  have e : l.length = s.card := length_order d s
  have i := factor_time B m.1 m.2
  have c := y.time
  rw [← b.smaller,← n] at c
  rw [b.lengths.1,b.lengths.2] at i
  rw [b.lengths.1] at t
  rw [e,← List.toFinset_card_of_nodup y.nodup] at j
  have d := card_le_card g.subset
  rw [g.size] at d
  exact invoice (card_le_card y.side.proper.1) b.add (card_pos.mpr b.side.nonempty) d c j i t

end FastLDMI.Arms.DNS
