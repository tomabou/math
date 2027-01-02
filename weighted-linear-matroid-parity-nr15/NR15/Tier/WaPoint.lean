import NR15.Tier.WaShared
import NR15.Tier.TzDeliver
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Terminal
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}


open Postorder.Split Contacts.Remap Branched.Refill Old Gauge Sparse
variable [NeZero n] {file : Refill.File F}
  {init π' p' : Fin n → ℤ} {cuts : Postorder.Split.Table} {form₀ : Form F (Fin n → F)}
  {o : ℕ} {rr : Route F n Y}

open NR15.Radius
variable {i j : Fin n}

theorem uncovered (s : Scene τ file r β p init J C W cuts form₀)
    (t : Point τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init file.count κ' π' p' G) :
    ∃ γ M, Pulls G M W ∧
      Footprint false κ' γ (Recording.label τ) π' p' (tones n file.rows) J (transport G C) M := by
  obtain ⟨γ,M,e⟩ := t.table
  rw [s.end_matrix] at e
  change ChildrenAt τ (owner (Recording.label τ) file.tape file.count) file.rows κ' γ C G M
    (basis n file.tape file.count) π' p' (file.price n file.count) (rowBits n file.rows) at e
  rw [s.end_basis,s.end_price] at e
  have v : Alt C := by
    rw [← s.end_matrix]
    exact Form.table_alt _ _
  obtain ⟨_,b⟩ := e.book
  have x := b.correct (Refill.odd _ _) e.signs _ (outer_ok e v s.cross)
  rw [Old.boundary,add_comm (onChildren _ _),sub_add_cancel] at x
  rw [x.chart.trans (e.link.change C),← s.chart] at x
  exact ⟨γ,M,e.link,x⟩

theorem point_bound (a : Old.Source τ file r β π p init J C W)
    (s : Scene τ file r β p init J C W cuts form₀)
    (t : Point τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init file.count κ' π' p' G)
    (w : Window ((Old.replay τ file form₀).price file.count) p' G (slack file.rows π init))
    (q : Recording.label τ i ≠ Recording.label τ j) :
    |shared file.tape i j 0 file.tape.1 - shared κ' i j 0 κ'.1| ≤ slack file.rows π init := by
  obtain ⟨_,_,l,b⟩ := uncovered s t
  change Window (file.price n file.count) _ _ _ at w
  rw [s.end_price] at w
  exact shared_bound (Phys.Reader.binary τ) a.book b w l (slack_nonneg _ _ _) q

end NR15.Small.Screen.Dual.Terminal
