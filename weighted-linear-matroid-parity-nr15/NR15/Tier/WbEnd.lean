import NR15.Tier.WbSettle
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
variable {δ₀ : ℤ}

structure Stitched (δ : ℤ) (τ : Reprice.Task X n) (y : Refill.File F)
    (β : Spin.Structure (Fin n)) (p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (κ' : Replace.Packet F) (π' p' : Fin n → ℤ) (G : Matrix (Fin n) (Fin n) F) : Prop where
  pair : PairMap τ G
  toll : Tolls τ π'
  pending : ∃ (γ : Spin.Structure (Fin n)) (D : Matrix (Fin n) (Fin n) F)
      (M : (Fin n → F) →ₗ[F] (Fin n → F)),
    (∀ i j, γ.together i j → β.together i j) ∧
    (∀ i j, D i j ≠ 0 → β.together i j) ∧
    NR15.Radius.Window p p' D δ ∧ IsUnit D ∧ Carries p p' D ∧ Preserves D (rowBits n y.rows) (rowBits n y.rows) ∧
    Pulls D M (relabel W G) ∧ Restitch.Played (orderTag n κ') γ.zone π' ∧
    Footprint true κ' γ (Recording.label τ) π' p' (tones n y.rows)
      (transport G J) (transport D C) M
  lengths : ∀ i : Fin n, |π' i - init i| + (Phys.Reader.Collect.ByOwner.spanAt κ' i.val:ℤ) ≤ (Phys.Reader.Collect.ByOwner.spanAt y.tape i.val:ℤ)


structure Trusted (δ : ℤ) (τ : Reprice.Task X n) (y : Refill.File F)
    (β : Spin.Structure (Fin n)) (p init : Fin n → ℤ)
    (J C : Matrix (Fin n) (Fin n) F) (W : (Fin n → F) →ₗ[F] (Fin n → F))
    (w : Sparse.Stage F) : Prop where
  realizes : ∃ κ' π' p' G vs' op,
    Stitched δ τ y β p init J C W κ' π' p' G ∧
    Indexed n y.rows κ' vs' ∧ GaugeAt τ op G ∧ w = (mount n y.rows κ' y.root π' vs',op)



theorem end_window (z : Scene τ file r β p init J C W cuts form₀)
    (t : Settled δ₀ τ (Old.replay τ file form₀) file.rows (rowBits n file.rows) init file.count κ' π' p' G) :
    Stitched δ₀ τ file β p init J C W κ' π' p' G := by
  obtain ⟨γ,D,M,e,k⟩ := t.table
  change NR15.Radius.Window (file.price n file.count) _ _ _ at k
  rw [z.end_price] at k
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
    fun i j d => (z.groups i j).mp (h.split _ _ d),k,h.unit,h.price,h.sides,h.link,e.played,b⟩,?_⟩
  exact fun i => (t.used i).trans_eq (final_length _ _ _ _)





end NR15.Small.Screen.Dual.Terminal
