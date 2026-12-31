import NR53.DuoPass

/-! The two folds together preserve the archived physical table, pivot geometry needed at exchange, and all prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}

theorem Archived.compact (m : Archived a α q x m₀ t) :
    ∃ β, Archived a β q x false (Reduce.Duo.pass n t) := by
  obtain ⟨P₀,A₀,H₀,c,g,f,r⟩ := m.stored
  obtain ⟨xs,b,_,u,β,Q₀,d,z,_⟩ := Spin.Fold.forest c (sign_odd _)
  obtain ⟨γ,e,y⟩ := d.trimmed (sign_odd _) (z.flat m.uniform) (Spin.Fold.folded_firm xs)
  obtain ⟨w,h⟩ := Reduce.Duo.pass_ok (t:=t) (n:=n) (xs:=xs) ⟨m.length.trans b.symm,u⟩
  have a₀ := z.trans e
  refine ⟨γ,⟨a₀.zone.trans m.sites.zone,fun V => a₀.edge (m.sites.closed V)⟩,
    a₀.flat m.uniform,?_,w.trans y.length,Q₀,A₀,H₀,y.kept h,g,
    fun i k d => f i k (a₀.cross d),r⟩
  rw [a₀.zone]
  exact m.other
end NR53.Branched
