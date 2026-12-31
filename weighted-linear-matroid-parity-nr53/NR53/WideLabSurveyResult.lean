import NR53.WideLabSurveyStock
import NR53.WideLabUpperWaveMove

/-! The accepted exchange needs no extra assumptions on future pivot reuse. -/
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

theorem Ready.lower (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (u : Stock x s M D m U) (two : 2 ≤ W.length)
    (scope : ∀ i ∉ c.zone, root i = i)
    (h₀ : P₀ w b t y) (a : w+weight p W = 0)
    (h : vac (A.C (term F W.reverse * t)) ≠ 0) (ch : Chose Δ c.zone A₀ t) :
    Allowed x M m U ∧ ∃ root' ρ' Z q P₁ A₁ C H e φ β Q G f T,
      Upper.Installed (x.job.session (Equiv.refl (Fin x.width))) c ρ ρ' π p (signs s) A₀ A
        w b t Z W q P₁ A₁ C H ∧
      Next x c root' ρ' (twist (Z++W) π) q (switched s (Z++W)) P₁ A₁ C H ∧
      (∀ i, root (root' i) = root i) ∧ (∀ i ∉ c.hidden, root' i = root i) ∧
      Moved x c root' (twist (Z++W) π) q (switched s (Z++W)) A₁ C W e φ β Q G f T ∧
      Eligible x M D Z := by
  obtain ⟨root',ρ',Z,q,P₁,A₁,C,H,e,φ,β,Q,G,f,T,g,n,v,l,j⟩ := d.result scope h₀ a h ch
  have t : Z.Nodup := List.Nodup.of_append_left g.reversal.nodup
  have z := d.eligible (d.partners two) h₀ a h ch u.compact u.padded u.uses u.bounded t
    (fun i => (g.reversal.mask ch i).trans ⟨And.right,fun h => ⟨d.contained h,h⟩⟩)
  obtain ⟨_,_,_,_,sz⟩ := capacity d h₀ a h ch
  exact ⟨⟨u.dimension,u.maximum,u.width,u.linear,sz.trans (Nat.mul_le_mul_left _ u.rank),
    ⟨D,Z,z,u.depth⟩,j.sound z⟩,root',ρ',Z,q,P₁,A₁,C,H,e,φ,β,Q,G,f,T,g,n,v,l,j,z⟩

end Wave
end NR53.Branched.UpperFile
