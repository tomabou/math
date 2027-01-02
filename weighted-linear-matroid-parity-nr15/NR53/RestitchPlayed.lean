import NR53.RestitchWitness
import NR53.FileMotion

/-! Extract the session evidence for the same postorder output as the physical principal pivot. -/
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

theorem Archived.played (f : Archived a α q x m₀ t) (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    let y := transition (revision n r p v l u x,t)
    Restitch.Played (orderTag n y.2.1) α.zone (leafFees n y.1) := by
  obtain ⟨C,b,m,z,_⟩ := g.form
  obtain ⟨_,k,_⟩ := m.pivot g.cost e
  let Y := revision n r p v l u x
  let X := orderJob Y t
  obtain ⟨P₀,A₀,H₀,M,j⟩ := f.prepare g c e m z
  rw [← M] at k
  obtain ⟨q',⟨P₁,A₁,H₁,D,U,W,_,p₁⟩,s₁,s₂⟩ := j.revised k
  have a₁ : (fun i : Fin n => (replace Y).2 i.val) =
      Spin.twist (a.used (J ∆ K) T) (fun i => x.2 i.val) := g.names.negate g.mask c _
  change Restitch.Played (X.next (Equiv.refl (Fin n))) α.zone (fun i => (replace Y).2 i.val)
  apply Restitch.played W j.length
  intro i h
  refine Eq.trans ?_ (congrFun a₁ i).symm
  rw [Layout.used,← Spin.twist_old (show i ∉ a.cuts T from fun v => j.outside i v h)]
  refine (j.readable.initial α.zone i h).trans ?_
  by_cases r : i ∈ a.order (J ∆ K) <;> simp [Spin.twist,r]

end NR53.Branched
