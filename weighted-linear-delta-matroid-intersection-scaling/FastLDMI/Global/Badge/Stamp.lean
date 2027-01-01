import FastLDMI.Global.Badge.Rename

/-! # Combining labels without a physical enumeration of all supports -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Badge
open Polar Bundle Arms Arbor Finder
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C : V → Prop} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {X Y : Info V K} {heads : Heads (NamesAt x e)}
    {o : W ≃ U} {s : Slots U}


structure Stamp (X Y : Info V K) (e : U → V) (k : U) (u : Record U K) : Prop where
  indices : u.indices = univ.erase k
  height : ∀ i, Y.height (e i) = if i = k then 0 else u.height i
  grade : Y.grade.submatrix e e = extendRows k (X.grade.submatrix e e) u
  pick : ∀ i j, e j ∈ Y.output (e i) ↔ i ≠ k ∧ ∃ v ∈ u.pick i, e j ∈ X.output (e v)

namespace Stamp
variable (y : Stamp X Y e k u)
include y

theorem change (t : ∀ i, e (o i) = g i) (m : o r = k) :
    Stamp X Y g r (pull o u) := by
  subst k
  rw [← show e ∘ o = g from funext t]
  constructor
  · ext i; simp [pull,y.indices]
  · intro i; simp [pull,y.height]
  · rw [← submatrix_submatrix,y.grade,← pull_extend]
    rfl
  intro i j
  simp only [Function.comp_apply,y.pick,ne_eq,Equiv.apply_eq_iff_eq,pull,mem_filter,
    mem_univ,true_and]
  exact and_congr_right fun _ => o.surjective.exists

theorem record (d : Ready P C x L X) (a : Surface P C x L)
    (t : Span C e) (z : ∀ i, e (heads i).val = i.val)
    (v : ∀ i ∈ u.indices, (d.family a t z).slots.Allowed (u.pick i)) :
    Y.read e = (d.family a t z).combine k u := by
  have w : ∀ i, i ≠ k → i ∈ u.indices := fun i p => by simp [y.indices,p]
  have r : ∀ i, (Y.read e).pick i = ((d.family a t z).combine k u).pick i := by
    intro i
    ext j
    by_cases p : i = k
    · simp [p,Info.read,Shelf.combine,y.pick]
    simp [Info.read,Shelf.combine,y.pick,p,d.mask a t z (v _ (w _ p))]
  unfold Info.read Shelf.combine
  congr 1
  · rw [y.indices,insert_erase (mem_univ _)]
  · exact funext y.height
  · rw [d.rows a t z,y.grade]
  exact funext r

end Stamp

end
end FastLDMI.Global.Badge
