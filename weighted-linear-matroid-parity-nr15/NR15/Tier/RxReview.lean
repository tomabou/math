import NR15.Tier.AwRun
import NR15.Tier.UeSolver
import NR15.Tier.RvDock

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

/-! The lower repair is confined to ordinary components. Everything outside
this subforest, including each virtual component, remains fixed. -/
structure Supply (w : Review.Data F) (book : Layout p T n)
    (α : Spin.Structure (Fin n)) (K : Matrix (Fin n) (Fin n) F)
    (P : Fin n → ℤ) (A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) : Prop where
  ready : Review.Prepared w book α K (rowBits n w.file.rows)
  kept : ∃ Y, Kept (orderTag n w.file.tape).Known true 0 α (w.old n) P (tones n w.file.rows) Y A
  raw : Forest.RawAt α A K
  fixed : ∀ i ∉ α.zone, P i = w.start n i

def finalPrices (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F) (n : ℕ) :=
  fun i : Fin n => (Review.hot_output solver w).2.1 i.val

structure Service (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F)
    (book : Layout p T n) (α β : Spin.Structure (Fin n)) (P Q : Fin n → ℤ)
    (A A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F))
    (G D : Matrix (Fin n) (Fin n) F) (O : Form F (Fin n → F)) : Prop where
  joined : Joined book α β P Q (Branched.signs (rowBits n w.file.rows))
    (finalPrices solver w n) A A₁ G D O (Review.hot_output solver w).1.1
      (Review.hot_output solver w).2.2
  cost : Assigned book α.zone (w.start n) (finalPrices solver w n)
  length : ∀ i : Fin n, |finalPrices solver w n i - w.start n i| +
    (spanAt (Review.hot_output solver w).1.1 i.val : ℤ) ≤ spanAt w.file.tape i.val
  sound : Splice.Sound n (Review.hot_output solver w).1
  size : (Review.hot_output solver w).1.1.1 ≤ 10*n
  pages : (Review.hot_output solver w).1.2.1.1 ≤ 6*w.rows
  free : ∀ i ∉ α.zone, finalPrices solver w n i = w.start n i
  pulls : Pulls D (Old.basis n (Review.hot_output solver w).1.1 (Review.hot_output solver w).1.1.1)
    (Gauge.relabel (Old.basis n w.file.tape w.file.tape.1) G)

set_option maxHeartbeats 900000 in
theorem Supply.repair (t : Supply w book α K P A) (iss : Issuer F) (g : HotSolves solver) :
    ∃ β Q A₁ G D O, Service solver w book α β P Q A A₁ G D O := by
  have e := t.ready
  have u := e.hot_maps (solver:=solver)
  obtain ⟨Y,k⟩ := t.kept
  have v := (e.hot_partitioned iss g).hot_record iss g u.1 k t.raw t.ready.layout.closed
    (Branched.sign_odd (rowBits n w.file.rows)) (fun i _ => e.rise i)
  rw [offsetSize,zero_add,← e.size,u.2.2,u.2.1,Nat.sub_zero] at v
  have y (i) (b : i ∉ α.zone) :
      finalPrices solver w n i = w.start n i := (e.hot_free iss g i b).1
  obtain ⟨β,Q,A₁,G,D,O,j⟩ := join_record v e.layout e.twin (Branched.sign_odd _) (fun i b =>
    ⟨(t.fixed i b).trans (y i b).symm,(e.hot_free iss g i b).2⟩)
  have x := e.hot_bounds iss g
  rw [e.width] at x
  refine ⟨_,_,_,_,_,_,j,v.fees,v.duration_le e.size y,e.hot_sound iss g,x.1,x.2,y,?_⟩
  obtain ⟨_,next⟩ := j.kept
  rw [Old.final_basis k.taped e.size,Old.final_basis next.taped j.count]
  exact pull j.motion.carry

structure Canonical (w : Review.Data F) (n W : ℕ) [NeZero n] : Prop where
  first : Branched.Rescan.Renew.Glue.RowFirst n w.lit
  normal : Normal n w.file
  colored : Tinted n w.file.rows w.file.tape w.runs
  rise : ∀ i, w.start n i ≤ w.old n i + 8
  width : ∀ j ∈ w.active, w.cols j ≤ W

def revised (w : Review.Data F) (n : ℕ) (i : Fin n) := w.old n i ≠ w.start n i

structure Breakdown (solver : Sparse.Input F → Sparse.Stage F) (w : Review.Data F)
    (W : ℕ) (G D V₁ V₂ : Matrix (Fin n) (Fin n) F) : Prop where
  before : Traces w.file.rows V₁ (Review.archiveAll solver w).1
  after : Traces w.file.rows V₂ (Review.archiveAll solver w).2
  size : Review.Sizes (W*(74*w.changed.card)) (w.cap*(74*w.changed.card)) (Review.archiveAll solver w)
  oldV : IsUnit V₁
  newV : IsUnit V₂
  oldW : IsUnit (Shoal.charged w.file.tape (revised w n))
  newW : IsUnit (Shoal.charged (Review.hot_output solver w).1.1 (revised w n))
  action : D = (V₂ * Shoal.charged (Review.hot_output solver w).1.1 (revised w n))⁻¹ *
    G * (V₁ * Shoal.charged w.file.tape (revised w n))

set_option maxHeartbeats 1000000 in
theorem Service.breakdown (y : Service solver w book α β P Q A A₁ G D O)
    (r : Supply w book α K P A) (c : Canonical w n W) (iss : Issuer F) (h : HotSolves solver) :
    ∃ V₁ V₂, Breakdown solver w W G D V₁ V₂ := by
  have t := r.ready
  have u := t.overall (t.gathered c.first iss h rfl c.normal c.colored c.rise
    y.joined.motion.gauge y.joined.rows)
  have s := t.ledger_size c.first h rfl c.normal c.colored c.rise c.width
  obtain ⟨V₁,V₂,r₁,r₂,z₁,z₂,u₁,u₂,d₂⟩ := u.action (pulls_full y.pulls)
  exact ⟨V₁,V₂,r₁,r₂,s,z₁,z₂,u₁,u₂,d₂⟩

end NR53.Repair.Actual.Middle.Veil
