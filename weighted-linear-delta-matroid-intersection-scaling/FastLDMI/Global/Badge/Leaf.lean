import FastLDMI.Global.Badge.Fork
import FastLDMI.Global.Finder.Leaf

/-! # Canonical signatures of ordinary leaves -/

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

structure Sprout (C : V → Prop) (h : V) (q : V → ℤ) (L : Matrix V V K)
    (X : Info V K) : Prop where
  off : Contained C X
  rate : ∀ i, C i → X.price i = q i
  age : ∀ i, C i → X.height i = if i = h then 0 else 1
  payload : ∀ i j, C i → C j → (j ∈ X.output i ↔ i ≠ h)
  one : ∀ i j, C i → C j → X.transform i j = (1 : Matrix V V K) i j
  rows : ∀ i j, C i → C j → X.grade i j = (1 : Matrix V V K) i j
  factor : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span C e →
    X.physical.submatrix e e * (L.submatrix e e)ᵀ = 1

namespace Sprout
variable (z : Sprout C h q L X)
include z

theorem trans (s : Span C e) : X.transform.submatrix e e = 1 := by
  ext i j
  rw [submatrix_apply,z.one _ _ (s.mem i) (s.mem j)]
  simp [Matrix.one_apply,s.inj.eq_iff]

theorem grade (s : Span C e) : X.grade.submatrix e e = 1 := by
  ext i j
  rw [submatrix_apply,z.rows _ _ (s.mem i) (s.mem j)]
  simp [Matrix.one_apply,s.inj.eq_iff]

theorem filled (a : C h) (w : ∀ i j, C i → C j → i ≠ h → j ≠ h → i = j) :
    Filled C h q L X := by
  refine ⟨z.off,?_,z.rate _ a,?_,?_⟩
  · intro i j p r m
    rw [z.age _ p,z.age _ r] at m
    split_ifs at m <;> first | contradiction | exact w _ _ p r (by assumption) (by assumption) | grind
  · intro W _ _ g s; rw [z.trans s,z.factor s]
  intro W _ _ g s
  rw [z.trans s,z.grade s,show X.price ∘ g = q ∘ g from funext fun i => z.rate _ (s.mem i)]
  exact ⟨Respects.one _,lead_one _⟩

theorem read (s : Span C e) (m : e k = h) : X.read e = leaf K k univ := by
  unfold Info.read leaf seed
  congr 1
  · split
    · rename_i w
      have u : Fintype.card U = 1 := by simpa [idle] using w
      obtain ⟨z,g⟩ := Fintype.card_eq_one_iff.mp u
      ext i; simp [(g i).trans (g k).symm]
    rfl
  · exact funext fun i => by simp [z.age _ (s.mem i),← m,s.inj.eq_iff]
  · rw [z.grade s]
    ext i j; simp [Star.delta,Matrix.one_apply,eq_comm]
  funext i; ext j
  by_cases g : i = k <;> simp [g,z.payload _ _ (s.mem _) (s.mem _),← m,s.inj.eq_iff]

end Sprout

end
end FastLDMI.Global.Badge
