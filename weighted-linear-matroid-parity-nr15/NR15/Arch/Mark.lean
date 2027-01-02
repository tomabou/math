import NR15.Contact.Rotate
import NR53.TieLabBlockExtend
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

def Clear (X : List (Fin n)) (V : Matrix (Fin n) (Fin n) F) :=
  V * Contact.mark F X = Contact.mark F X ∧ Contact.mark F X * V = Contact.mark F X

theorem clear (u : Block Z V) (d : ∀ i ∈ Z, i ∉ X) : Clear X V := by
  have w : Inside {i | i ∈ X} (Contact.mark F X) := by
    intro i j h
    by_cases t : i = j
    · subst j
      by_cases h₀ : i ∈ X
      · exact ⟨h₀,h₀⟩
      exact (h (by simp [Contact.mark,h₀])).elim
    exact (h (by simp [Contact.mark,t])).elim
  have x := Set.disjoint_left.mpr (show ∀ ⦃i⦄, i ∈ Z → i ∉ {j | j ∈ X} from d)
  exact ⟨u.left w x,u.right w x⟩

theorem mark_tr (F : Type) [Field F] (X : List (Fin n)) :
    (Contact.mark F X)ᵀ = Contact.mark F X := by simp [Contact.mark]

theorem Clear.tr (v : Clear X V) : Clear X Vᵀ := by
  constructor
  · simpa only [transpose_mul,mark_tr] using congrArg Matrix.transpose v.2
  simpa only [transpose_mul,mark_tr] using congrArg Matrix.transpose v.1

theorem Clear.flip (v : Clear X V) (h : IsUnit V) : Clear X V⁻¹ := by
  have p : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  have q : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)
  constructor
  · simpa only [← Matrix.mul_assoc,p,one_mul] using
      (congrArg (V⁻¹ * ·) v.1).symm
  simpa only [Matrix.mul_assoc,q,mul_one] using (congrArg (· * V⁻¹) v.2).symm

theorem Clear.pivot (v : Clear X V) (p : Equations A C X) :
    Equations (transport V A) (transport V C) X := by
  have a : mix (transport V A) 1 X * V = V * mix A 1 X := by
    rw [mix_eq,mix_eq,transport,Matrix.one_mul,Matrix.add_mul,Matrix.mul_add,
      Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one]
    simp only [Matrix.mul_assoc,v.1,v.2,v.tr.1]
  have b : mix 1 (transport V A) X = V * mix 1 A X * Vᵀ := by
    rw [mix_eq,mix_eq,transport,Matrix.one_mul,Matrix.mul_add,Matrix.add_mul]
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc,v.1,v.2,v.tr.1,v.tr.2]
  rw [eqn,b,show transport V C = V*C*Vᵀ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,a,
    Matrix.mul_assoc _ _ C,eqn.mp p]


end NR15.Arch
