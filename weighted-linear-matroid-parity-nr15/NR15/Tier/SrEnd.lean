import NR15.Tier.SrAuthorize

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


theorem conclude_station (z : Scene τ file r β p init J C W cuts form₀)
    (t : Station τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init file.count κ' π' p' G) :
    Restitched τ file β p init J C W κ' π' p' G := by
  obtain ⟨γ,D,M,e⟩ := t.table
  rw [z.end_matrix] at e
  change Retie.Polished τ (owner (Recording.label τ) file.tape file.count) file.rows κ' γ C D M
    (relabel (basis n file.tape file.count) G) π' p' (file.price n file.count) (rowBits n file.rows) at e
  rw [z.end_basis,z.end_price] at e
  have v : Alt C := by
    rw [← z.end_matrix]
    exact Form.table_alt _ _
  have b := unmask e v z.cross
  rw [relabel_chart,← z.chart] at b
  have h := e.table
  refine ⟨t.pair,h.toll,⟨γ,D,M,fun i j d => (z.groups i j).mp (h.sub _ _ d),
    fun i j d => (z.groups i j).mp (h.split _ _ d),h.unit,h.price,h.sides,h.link,e.played,b⟩,?_⟩
  exact fun i => (t.used i).trans_eq (final_length _ _ _ _)




def dispatch (n a : ℕ) (labels peers : Mem ℕ) (z : Cabinet F) : Sparse.Stage F :=
  let w := Observed.post n a labels z
  (w.1,Sparse.combine n (Sparse.pairInit F n peers) w.2)

theorem dispatch_ok (s : Scene τ file r β p init J C W cuts form₀)
    (h : CheckPoint τ (Old.replay τ file form₀) file.rows (rowBits n file.rows)
      init file.count (record (Uncut.thin z)) (leafPrice n (Uncut.thin z))
      (evalAt n (Uncut.thin z).1.1.1.2))
    (w : Licensed n file.rows z)
    (u : Adjacent τ labels) :
    ValidOutput τ file β p init J C W (dispatch n file.rows file.root labels z) := by
  have t := polished h
  have done := conclude_station s t
  obtain ⟨_,_,_,j⟩ := t.table
  obtain ⟨_,b⟩ := j.clean
  have l : Indexed n file.rows (Observed.result n z).1 (directory n file.rows z) :=
    ⟨w.length,w.count,w.map b⟩
  exact ⟨_,_,_,_,_,_,done,l,(gauge_start F u).merge _,rfl⟩

end NR15.Small.Screen.Dual.Terminal

