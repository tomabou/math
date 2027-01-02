import NR15.Arch.Mark
import NR15.Root.Color
import NR15.Handoff.Twin
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Arch

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix NR15.Contact
open NR53.Repair NR53.Repair.Actual.Forest
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m k l d : ℕ}
  {A C V U : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {Z Y : Set (Fin n)} 
  {e : Fin m ↪ Fin n} {s : Fin n → Bool}

variable {x : Flip.Request F} {R : Grid F × Grid F} {K : Matrix (Fin n) (Fin n) F}

def swap (x : Flip.Request F) (R : Grid F × Grid F) : Flip.Request F :=
  ((x.1.1,x.1.2.1,R.1),x.2)

theorem reduced (g : Flip.Correct x A s X) (p : Principal X A C) (b : Alt C)
    (h : Clear X U) (w : IsUnit U) (v : Graded U s id)
    (t : A = transport U K) (f : Handoff.Twin d n K R)
    (u : ∀ i : Fin n, s i = true ↔ i.val < d) :
    Flip.Correct (swap x R) K s X ∧
    Flip.Encodes (Flip.run (swap x R)) (transport U⁻¹ C) (switched s X) := by
  have q : transport U⁻¹ A = K := by
    rw [t,transport_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp w),transport_one]
  have a := (h.flip w).pivot (p.equations g.src.alt g.nodup g.legal)
  rw [q] at a
  have k : Alt K := q ▸ transport_alt U⁻¹ g.src.alt
  have z := Root.Schur.inverse_grade v (fun _ => rfl) (regular_iff.mpr w)
  have y : Graded K s Bool.not := by
    intro i j m
    rw [← q] at m
    obtain ⟨i₀,j₀,l,r,c⟩ := transport_trace m
    have e₀ : s i₀ = s i := z _ _ l
    have e₁ : s j₀ = s j := z _ _ r
    rw [← e₀,← e₁]
    exact g.src.graded _ _ c
  have b₀ : Flip.Correct (swap x R) K s X :=
    ⟨⟨g.src.size,g.src.color,fun i j c => f.fst i j ((u i).mp c) j.isLt,k,y⟩,g.mask,g.nodup,
      corner_regular a⟩
  exact ⟨b₀,Flip.correct b₀ (a.principal k) (transport_alt _ b)⟩


end NR15.Arch
