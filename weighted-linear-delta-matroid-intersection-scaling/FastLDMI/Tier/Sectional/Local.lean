import FastLDMI.Tier.Sectional.Grow
import FastLDMI.Tier.Sectional.Confined
import FastLDMI.Frontier.Omit
import FastLDMI.Rebuild.Down

/-! # Price constraints restricted to the currently active block -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Sectional
open Polar Bundle Arbor
noncomputable section
variable {I J L K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq L] [Field K]
  {C P : I → Prop} {D : J → Prop} {E : L → Prop}
  {A : Matrix I J K} {B : Matrix J L K} {X Y : Matrix I I K}
  {i j : I}

variable [Fintype I] {F G : Polar.Change I K} {R : Rep I K}
  {U W : Finset I} {x : H I → K}


open Polar.Frontier
variable {q r : I → ℤ} {l : ℤ}

def Allowed (C : I → Prop) (q : I → ℤ) (X : Matrix I I K) : Prop :=
  ∀ ⦃i j⦄, C i → C j → X i j ≠ 0 → -q i ≤ q j

namespace Allowed

theorem of_respects (h : Respects (-q) q X) : Allowed C q X :=
  fun _ _ _ _ n => h n

theorem congr (h : Allowed C q X) (e : ∀ i, C i → r i = q i) : Allowed C r X := by
  intro i j u v n
  rw [e i u,e j v]
  exact h u v n

theorem kept (h : Allowed C q X) : Respects (-q) q (keep C X) := by
  classical
  intro i j n
  by_cases t : C i ∧ C j
  · apply h t.1 t.2
    rwa [keep,of_apply,if_pos t] at n
  exact (n (if_neg t)).elim

theorem reduce (h : Allowed C (raised C i l q) X) (a : Alt X) (p : 0 ≤ l) :
    Allowed C q X := by
  have t : Allowed C (grow q i l) X := h.congr (fun _ w => (extend_eq w _ _).symm)
  have y := slide_down (keep_alt C a) p t.kept
  intro x z u v n
  apply y (i:=x) (j:=z)
  exact show keep C X x z ≠ 0 from by rw [keep,of_apply,if_pos ⟨u,v⟩]; exact n

theorem add (h : Allowed C q X) (k : Respects (-q) q Y) : Allowed C q (X+Y) := by
  intro i j u v n
  by_cases p : X i j = 0
  · apply k (i:=i) (j:=j)
    rwa [Matrix.add_apply,p,zero_add] at n
  exact h u v p

theorem cleaned (h : Allowed C (flipPrice q {i}) X) (a : Alt X) :
    Allowed C q (clean i X) := by
  intro j k v w n
  have y : j ≠ i := by rintro rfl; exact n (clean_here _ a _)
  have z : k ≠ i := by
    rintro rfl
    exact n (by rw [(clean_alt _ a).skew,clean_here _ a,neg_zero])
  rw [clean_away y z] at n
  simpa [flipPrice,y,z] using h v w n

theorem conjugate (h : Allowed C q X) (g : Trial.Confined C Y) (u : Respects q r Y) :
    Allowed C r (Yᵀ * X * Y) := by
  have l := (u.transpose.mul h.kept).mul u
  have t : Trial.EqualOn C (keep C X) X := by
    intro i j a b
    exact if_pos ⟨a,b⟩
  intro i j a b n
  apply l (i:=i) (j:=j)
  rw [t.change g i j a b]
  exact n

end Allowed


end
end FastLDMI.Tier.Sectional
