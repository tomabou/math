import NR53.FileSetup
import NR53.FilePage

/-! The physical and interior passes agree on the new global matrix, the leaf and exposed prices, the total dual and every local record. -/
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

def Registered (a : Layout p S n) (α : Spin.Structure (Fin n)) (q : Fin n → ℤ)
    (u : ArchiveOut F) :=
  Archived a α q u.1 true u.2.1 ∧ ∀ i ∈ α.zone, u.2.2.1 i.val = q i

theorem Archived.change (f : Archived a α q x m₀ t) (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) :
    ∃ q', Registered (a.restrict e.sub) α q' (transition (revision n r p v l u x,t)) ∧
      ∑ i, q' i = ∑ i, q i := by
  obtain ⟨C,b,m,z,_⟩ := g.form
  obtain ⟨B,k,y,_⟩ := m.pivot g.cost e
  let Y := revision n r p v l u x
  let X := orderJob Y t
  have h : Flip.Encodes (replace Y).1 B (Spin.switched b (a.used (J ∆ K) T).reverse) :=
    Flip.correct (g.names.valid g.mask c m z e) k y.alt
  obtain ⟨P₀,A₀,H₀,M,j⟩ := f.prepare g c e m z
  rw [← M] at k
  obtain ⟨q',⟨P₁,A₁,H₁,D,U,W,_,p₁⟩,s₁,s₂⟩ := j.revised k
  have a₁ : (fun i : Fin n => (replace Y).2 i.val) =
      Spin.twist (a.used (J ∆ K) T) (fun i => x.2 i.val) := g.names.negate g.mask c _
  have a₂ : signs (fun i : Fin n => (replace Y).1.2.1 i.val) =
      Spin.twist (a.used (J ∆ K) T) (signs b) := by
    rw [show (fun i : Fin n => (replace Y).1.2.1 i.val) =
      Spin.switched b (a.used (J ∆ K) T).reverse from funext h.color,side_change]
  refine ⟨q',⟨⟨f.sites.restrict e.sub,?_,?_,f.length,?_⟩,?_⟩,s₂⟩
  · change α.uniform (signs (fun i => (replace Y).1.2.1 i.val))
    rw [a₂]
    exact (j.same.change j.closed).congr (fun i l =>
      Spin.twist_old (fun w => j.outside i w l))
  · intro i l
    change q' i = (fun i : Fin n => (replace Y).2 i.val) i
    rw [a₁,s₁ _ l,Layout.used,← Spin.twist_other (show i ∉ a.order (J ∆ K) from
      fun h => l (j.leaves _ h))]
    simp [Spin.twist,f.other i l]
  · refine ⟨P₁,A₁,H₁,?_⟩
    change Spin.Kept (orderTag n X.output.1).Known true 0 α
        (fun i => (replace Y).2 i.val) q' (signs (fun i => (replace Y).1.2.1 i.val)) P₁ A₁ ∧
      Wedge.Legal q' (signs (fun i => (replace Y).1.2.1 i.val)) H₁ ∧
      (∀ i k, α.together i k → H₁.val (axis F i) (axis F k) = 0) ∧
      Spin.physical (Spin.forestForm H₁ A₁) = readable n (replace Y)
    rw [a₁,a₂,same_board h]
    exact ⟨Postorder.Job.again W,D.legal,D.cross,U⟩
  · intro i l
    change X.output.2.1 (Equiv.refl (Fin n) i).val = _
    refine (Postorder.Job.final_charge X (Equiv.refl (Fin n)) i).trans ?_
    rw [show X.count = α.nodes from j.length]
    exact p₁ i l

end NR53.Branched
