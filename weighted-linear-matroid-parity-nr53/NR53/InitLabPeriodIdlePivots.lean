import NR53.WideLabSurveyResult
import NR53.WideLabShortThin

/-! If each outside axis has a partner, an empty reversal has eligible compressed input and zero physical pivots. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
open Rounds Contacts.Remap
variable {m U : ℕ} {δ : ℝ}

theorem Ready.idle_pivots (d : Ready x r c root ρ π p s P₀ A₀ A ∅ [])
    (u : Stock x s M D m U) (away : Partners c.zone)
    (scope : ∀ i ∉ c.zone, root i = i) :
    Allowed x M m U ∧ Eligible x M D [] ∧ (Flip.build x.flipArg).2.1.1 = 0 := by
  have b := d.tape.clean.build
  have h₀ := b.good.sound.empty
  have a : (0:ℤ) + weight p [] = 0 := by simp [weight]
  have h : vac (A.C (term F (([] : List (Fin x.width)).reverse) * 1)) ≠ 0 := by
    rw [List.reverse_nil, show term F ([] : List (Fin x.width)) = 1 from rfl, one_mul, Form.one, map_one]
    exact one_ne_zero
  have ch : Chose ∅ c.zone A₀ 1 := by
    exact ⟨[],by simp,fun i => by simp,b.confined.one.symm⟩
  obtain ⟨root',ρ',Z,q,P₁,A₁,C,H,e,φ,β,Q,G,f,T,g,n,v,l,j⟩ := d.result scope h₀ a h ch
  have z := d.eligible away h₀ a h ch u.compact u.padded u.uses u.bounded
    (Z:=[]) (by simp) (fun i => by simp)
  obtain ⟨_,_,_,_,sz⟩ := capacity d h₀ a h ch
  exact ⟨⟨u.dimension,u.maximum,u.width,u.linear,sz.trans (Nat.mul_le_mul_left _ u.rank),
    ⟨D,[],z,u.depth⟩,j.sound z⟩,z,d.pivots (Z:=[]) (fun i => by simp) (by simp)⟩

end Wave

end NR53.Branched.UpperFile
