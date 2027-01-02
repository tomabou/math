import NR53.FileSetup
import NR53.FilePage

/-! The number of changed real axes is bounded by twice the number of rows, even in the presence of singleton units. -/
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

theorem Holds.realChanges (g : Holds A w L J S a d v l x)
    (c : Masks u K T) (e : Tight A w L J S K T) : (a.order (J ∆ K)).length ≤ 2*d := by
  obtain ⟨C,b,m,z,h⟩ := g.form
  have w := g.names.valid g.mask c m z e
  have t := Spin.block_size z.alt z.graded w.legal
  change Fintype.card {i // i ∈ (a.used (J ∆ K) T).reverse} ≤ _ at t
  rw [h,Fintype.card_subtype] at t
  have N : (a.order (J ∆ K)).Nodup := Spin.legs_nodup a.pair (nodup_toList _) _
  rw [← List.toFinset_card_of_nodup N]
  refine le_trans (Finset.card_le_card ?_) t
  intro i j
  exact mem_filter.mpr ⟨mem_univ i,List.mem_reverse.mpr
    (List.mem_append_left _ (List.mem_toFinset.mp j))⟩

end NR53.Branched
