import NR15.Tier.WfCut
import NR15.Tier.SwFirst
import NR15.Tier.SrLoc
import NR53.TieLabRetieRank
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}

variable {init : Fin n → ℤ} {cuts : Postorder.Split.Table}
local notation "r₀" => Old.replay τ y H₀
local notation "u₀" => Route.columns r₀ o b
local notation "k₀" => onChildren (Route.owner r₀ (o+b)) (Route.contact r₀ o)


def Quiet (q : Fin n → Y) (π init : Fin n → ℤ) (i : Fin n) :=
  ∀ j, q j = q i → init j = π j

def Exact (q : Fin n → Y) (π init P p : Fin n → ℤ) (G : Matrix (Fin n) (Fin n) F) :=
  ∀ j i, Quiet q π init j → G⁻¹ j i ≠ 0 → p i ≤ P j

theorem old_chart (h : Prior τ y r π J H₀ m β T A₀)
    (c : Old.Scene τ y r α p init J C W cuts H₀) (u : m ≤ y.count)
    (e : ChildrenAt τ ((r₀).owner m) y.rows κ γ ((r₀).contact m) G M
      ((r₀).basis m) π' p' ((r₀).price m) color) :
    physical (forestForm Contacts.emptyForm A₀) = Uncut.change (onChildren ((r₀).owner m) (Repair.transport G ((r₀).contact m))) M := by
  rw [forestForm]
  have z₁ : A₀.trans (pairing Contacts.emptyForm) = A₀ := by
    ext x
    exact Contacts.empty _
  have k : LocalMap ((r₀).owner m) ((r₀).basis m) := by
    rw [h.basis]
    exact local_built h.tape.clean.built (fun _ _ y => (h.same _ _).mpr y)
  have t : Uncut.change ((r₀).contact m) ((r₀).basis m) = J := by
    obtain ⟨M,_,u,f⟩ := accumulated (fun i hi => c.flow.rows i (by omega : i < y.count)) (k:=m) rfl
    rw [u,transport_change,f]
    exact c.raw
  rw [z₁,h.same_change,← Retie.same_group e.split,e.link.change,change_local k,t]

end NR15.Radius
