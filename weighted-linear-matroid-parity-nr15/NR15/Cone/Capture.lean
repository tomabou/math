import NR15.Cone.Gather
import NR15.Contact.Relabel
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cone

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}
open NR15.Cedar NR53.Branched.Restitch
variable {f g : Replace.Packet F} {Z : Set (Fin m)} {G : Set (Fin n)}
  {μ : Fin n → Prop} {φ : Fin m → Prop} {b₀ b₁ : ℕ} {θ : Bool}
  {R : Request F} {ν : Reprice.Task (Ordinary.Name p T) m}
variable {ν₀ : Reprice.Task (Ordinary.Name p S) m} {S₀ : Postorder.Split.Table}
set_option quotPrecheck false


open NR53.Repair.Actual.Middle
variable [NeZero n] [NeZero m] {a₁ : Layout p T m}
  {C U : Matrix (Fin n) (Fin n) F}
  {V : Matrix (Fin m) (Fin m) F} {R₁ : Grid F × Grid F}

variable {N H Q : ℕ} {mask : Mem Bool} {grid : Grid F}
open NR53.Skew

local notation "P₁" => refolded (copy R) S₀
open NR53.Wedge.Spin.Fold

theorem capture (z₀ : Placed ν₀ a e (copy R).1 (copy R).2.1 (copy R).2.2)
    {side₀ : Fin n → Bool} (b : Flip.Encodes R.2.1.1 C side₀) :
    Contact.Copy C (readable m (P₁).1.table) e (Contact.silence R) (Contact.address R)
      (Contact.rows R) side₀ ∧
    (∀ j ∈ Set.range a.leg, ∃ i : Fin m, e i = j ∧ Contact.silence R i.val = 0) := by
  have t : Assign (copy R).1.1 e side₀ := by
    rw [← (show (fun i : Fin n => R.2.1.1.2.1 i.val) = side₀ from funext b.color)]
    exact z₀.assigned
  rw [refolded_eq]
  exact ⟨Contact.copied (v:=(copy R).2.1) (f:=(copy R).1) b t z₀.mark,
    fun _ h => Contact.survives z₀.maps z₀.mark h⟩

theorem prepared {e₀ : T ⊆ S} (z₀ : Placed ν (a.restrict e₀) e (copy R).1 (copy R).2.1 (copy R).2.2)
    (arc : Archived (a.restrict e₀) α q R.2.1 true R.2.2)
    (b : Played (orderTag n R.2.2) α.zone (leafFees n R.2.1))
    (s₁ : Sorted n R.2.2)
    (bits : ∀ i ∈ α.zone, ¬touch a J i → (R.2.1.1.2.1 i.val = true ↔ i.val < d))
    (sep : Pine.Separate n R.2.2 (touch a J))
    (y₀ : Laurel.Preserved n (proxy x f) (proxy R.2.1 R.2.2) (Pine.plain n f (touch a J)))
    (a₀ : Rebuilt A w L K T u P₁)
    (j₀ : Names a₁ (copy R).2.1) (p₁ : Middle.Proper m (Branched.start (convert P₁).1 0))
    (h₁ : Handoff.Twin (Contact.rows R) m V R₁)
    (z₁ : Repair.transport ((Reel.uncharged f (touch a J) f.1).submatrix e e) V =
      readable m (P₁).1.table) :
    Regrade.PartialRead m (Contact.rows R) (Branched.start (convert P₁).1 0)
      (P₁).1.table (touch a₁ J) R₁ := by
  have h := marked_iff z₀.maps z₀.names j₀ J
  have dim : (P₁).1.width = m := z₀.assigned.size
  obtain ⟨s₂,q₂⟩ := clipped (S₀:=S₀) z₀ arc b s₁ bits (fun i => (h i).mp) sep (fresh_bound a₀ dim)
  have t := (crop_map (S₀:=S₀) z₀ arc).1
  rw [submatrix arc y₀ t h] at z₁
  exact read a₀ dim p₁ s₂ q₂ h₁ z₁


end NR15.Cone
