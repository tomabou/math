import NR15.Flag.ClusterPay
import NR15.Flag.OrderedLane

/-! A saved numbering of the participating arms suffices to read
any reset interval and the exact coefficient of every arm. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


namespace Braid
open Cluster Numerical
variable {c : Braid w tip ord pos} {key : J → ℕ}
    {a : Cluster.Input F} {v : J}


structure Indexed (c : Braid w tip ord pos) (key : J → ℕ) (a : Cluster.Input F) : Prop where
  pairs : a.1 = (c.n,c.jump)
  loc : ∀ i < c.n, a.2.2.1 i = key (c.item i)
  val : ∀ i < c.n, a.2.2.2 i = c.coeff i
  inside : ∀ v, key v < a.2.1
  sorted : ∀ v w, ord v < ord w ↔ key v < key w

namespace Indexed
variable (h : Indexed c key a)
include h

theorem key_le {u v : J} : key u ≤ key v ↔ ord u ≤ ord v := by
  rw [← not_lt,← h.sorted,not_lt]

theorem array : (Cluster.marked a).2 = c.stack := by
  simp only [Cluster.marked,h.pairs,stack]

theorem left_end (u : j < c.stack.1) :
    left (Cluster.marked a) j = key (c.route.entry j) := by
  rw [at_left (h.array.symm ▸ u),h.array]
  exact h.loc _ (c.entries.bounds _ u)

theorem right_end (u : j < c.stack.1) :
    right (Cluster.marked a) j = key (c.item (c.last j)) := by
  rw [at_right (h.array.symm ▸ u),h.array]
  change a.2.2.1 (if j+1 < c.stack.1 then c.stack.2 (j+1)-1 else a.1.1-1) = _
  rw [h.pairs]; exact h.loc _ (c.ends u).1

theorem separated : Fill.Disjoint (Cluster.marked a).2.1 (left (Cluster.marked a)) (right (Cluster.marked a)) := by
  rw [h.array]
  constructor
  · intro j u
    rw [h.left_end u,h.right_end u,h.key_le]
    exact (c.slot (c.ends u).1 u (c.ends u).2).1
  intro i j d u
  rw [h.left_end u,h.right_end (d.trans u),← h.sorted]
  exact c.separates u d

theorem slot_entry : (Cluster.output a).2.1 (key v) = j+1 ↔
    j < c.stack.1 ∧ c.within j v := by
  rw [show (Cluster.output a).2.1 = Cluster.marks (Cluster.marked a) from rfl,Cluster.marks,
    Fill.at_slot h.separated (show key v < (Cluster.marked a).1.2.1 from h.inside v),h.array]
  apply and_congr_right; intro u
  rw [h.left_end u,h.right_end u,h.key_le,h.key_le]
  rfl

theorem unique {k : ℕ} (u : i < c.n) (d : k < c.n)
    (e : a.2.2.1 i = a.2.2.1 k) : k = i := by
  rw [h.loc _ u,h.loc _ d] at e
  rcases lt_trichotomy k i with g|g|g
  · exact ((h.sorted _ _ |>.mp (c.ordered k i g u)).ne e.symm).elim
  · exact g
  exact ((h.sorted _ _ |>.mp (c.ordered i k g d)).ne e).elim

theorem active (u : i < c.n) : (Cluster.output a).2.2 (key (c.item i)) = c.factor i := by
  change factors a _ = _
  rw [← h.loc i u,factors,weights]
  simp only [h.pairs]
  rw [scatter_on u (fun k v e => by rw [h.unique u v e]),h.val i u,Ratio.read u.le]
  rfl

theorem inactive (u : ∀ i < c.n, key v ≠ key (c.item i)) :
    (Cluster.output a).2.2 (key v) = 0 := by
  change factors a _ = _
  rw [factors,weights]
  simp only [h.pairs]
  exact scatter_off fun i t => by rw [h.loc _ t]; exact u i t

end Indexed
end Braid
end NR15.Flag.Ordered.TF
