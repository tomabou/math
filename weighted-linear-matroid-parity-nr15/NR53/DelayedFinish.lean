import NR53.DelayedAppend
import NR53.DelayedMerged
import NR53.Constellation

/-! An issue step joins every earlier contact. A nonzero correction on a narrow hub also promotes its singleton group. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x z : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}

variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}

def trigger (R : Hubs D H) (M : Table F H I) (L : Posted F I) (i : I) :=
  R.conflict M L i ∨ (M (R.ofAxis i)).entry i ≠ 0

def finish (R : Hubs D H) (M : Table F H I) (L : Posted F I) (i : I) (a : H) :
    Table F H I :=
  if trigger R M L i then merge M a (R.collect M L i) else M

omit [Fintype U] in
theorem finish_congr (e : M k = M l) :
    finish R M L i a k = finish R M L i a l := by
  unfold finish
  split
  · exact merge_congr e
  · exact e

omit [Fintype U] in
theorem keep_exists (R : Hubs D H) (M : Table F H I) (L : Posted F I) (i : I) :
    ∃ a, R.Keeps M L i a := by
  let T := {n | ∃ k, hit M (R.collect M L i) k ∧ (M k).time = n}
  have s : T.Nonempty := ⟨_,_,collect_self,rfl⟩
  obtain ⟨a,h,e⟩ := Nat.sInf_mem s
  refine ⟨a,h,fun k u => ?_⟩
  rw [e];exact csInf_le (OrderBot.bddBelow T) ⟨k,u,rfl⟩

theorem Sheet.finish_hit (b : Sheet E M) (e : L.sees D i j) (a : H) :
    finish R M L i a (R.ofAxis i) = finish R M L i a (R.ofAxis j) := by
  unfold finish
  split
  · rw [merge,merge,ite_eq_left collect_self,ite_eq_left (collect_hit e)]
  next u =>
    apply b.pin_eq
    by_contra v
    exact u (.inl ⟨j,e,Ne.symm v⟩)

namespace Frame
variable (b : Frame E M L σ)
include b

theorem finish_link (c : ¬L.used i) (x : I → F) (a : H)
    (l : I) (u : (L.add i x).used l) (j : I) (v : (L.add i x).used j)
    (d : (L.add i x).v l ⬝ᵥ D.B *ᵥ (L.add i x).v j ≠ 0) :
    finish R M (L.add i x) i a (R.ofAxis l) = finish R M (L.add i x) i a (R.ofAxis j) := by
  rcases u with rfl|h
  · exact b.finish_hit ⟨v,by rw [D.form.skew];exact neg_ne_zero.mpr d⟩ _
  rcases v with rfl|z
  · exact (b.finish_hit (L:=L.add j x) (j:=l) (i:=j) ⟨Or.inr h,d⟩ a).symm
  rw [L.same c z,L.same c h] at d
  exact finish_congr (b.linked _ h _ z d)

end Frame

end Delayed
end NR53.Skew.Hubs
