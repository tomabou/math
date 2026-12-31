import NR53.RefillState
import NR53.PrintPick
import NR53.ReachTaped
import NR53.GroupFixed

/-! Fix the reversal list by the free axes of the actual mask. This orientation keeps the certified exterior scalar unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin
variable {F : Type} [Field F] {n : ℕ}
  {p s q : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L : Set (Fin n)}
  {B C : Plate F n} {P Q : FamilyOut F (Fin n)}
  {a t : ℕ} {x y : Ext F (Fin n → F)} {w b : ℤ}
  {H : Type} {U V : H → FamilyOut F (Fin n)} {S : Set H}
open Phys Phys.Reader NR53.Branched.Refill
variable [DecidableEq F] {J : Type} {D : Skew.Family F (Fin n) J} {R : Hubs D H}
  {π : Fin n → ℤ} {f g : Fin n → Fin n}
  {G : Fin n → FamilyOut F (Fin n)} {α : Spin.Structure (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : Matrix (Fin n) (Fin n) F} {d : File F} {o : ℕ}
open Recovery Groups Wedge.Recover Substitute.Pool
variable {Z : Finset (Fin n)} {m : ℕ} {c : Fin m → ℤ} {v : Recovery.Labels.Return F}
  {T : H → Tagged F (Fin n) (Fin m)} {A : Form F (Fin n → F)}
  {Δ : Set (Fin n)}

def singles (Z : Finset (Fin n)) := Z.toList.reverse

theorem singles_nodup (Z : Finset (Fin n)) : (singles Z).Nodup :=
  List.nodup_reverse.mpr (nodup_toList Z)

theorem singles_mem : i ∈ singles Z ↔ i ∈ Z := by
  simp only [singles,List.mem_reverse,mem_toList]

theorem singles_term (Z : Finset (Fin n)) : term F (singles Z).reverse = fixedAxes F Z := by
  rw [singles,List.reverse_reverse]
  rfl

theorem singles_weight (p : Fin n → ℤ) (Z : Finset (Fin n)) :
    weight p (singles Z) = ∑ i ∈ Z, p i := by
  rw [singles,weight,List.map_reverse,List.sum_reverse,← List.sum_toFinset _ (nodup_toList _),
    toList_toFinset]

end NR53.Branched.Rescan.Period
