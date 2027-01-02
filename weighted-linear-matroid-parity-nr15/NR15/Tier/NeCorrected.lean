import NR15.Tier.NdClean
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Shoal

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel NR53.Branched.Rescan.Period
open NR53.Phys.Bands NR53.Phys.Reader.Collect
open NR53.Postorder NR53.Postorder.Split NR53.Postorder.Split.Pages
variable {d₀ : ℕ} {a₀ : Fin n → Fin n} {Z : Mem Bool} {b₁ : Bank.New F n}

open NR15.Radius NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
local notation "S₀" => batch n d p H v old newer z x

open NR15.Filtered NR15.Reel NR15.Log NR53.Branched.Refill
open Matrix
variable {κ κ' : Replace.Packet F} {μ : Fin n → Prop}


structure Correction (solver : Sparse.Input F → Sparse.Stage F) (s : Raise.Batch F)
    (κ : Replace.Packet F) (W changes : ℕ) (μ : Fin n → Prop) (G D V₁ V₂ : Matrix (Fin n) (Fin n) F) : Prop where
  before : Traces s.rows V₁ (Review.archiveAll solver s.run).1
  after : Traces s.rows V₂ (Review.archiveAll solver s.run).2
  size : Review.Sizes (W*(148*changes)) (s.cap*(148*changes)) (Review.archiveAll solver s.run)
  center : Transmit.Middle s.rows (Review.hot_output solver s.run).2.2
    (Review.archiveAll solver s.run) V₁ V₂ G
  oldV : IsUnit V₁
  newV : IsUnit V₂
  oldW : IsUnit (charged κ μ)
  newW : IsUnit (charged (s.changes solver).2.1 μ)
  action : D = (V₂ * charged (s.changes solver).2.1 μ)⁻¹ * G * (V₁ * charged κ μ)

set_option maxHeartbeats 1800000 in
theorem Material.corrected
    (a : Material τ A c L J l z x (S₀) labels solver X W u B ν G D)
    (e : Bar.File τ z x d)
    (b : Holds A w L J S (Branched.layout τ) d v l x)
    (o : Observe J (chosen p old) (chosen p newer))
    (iss : Issuer F) (h : HotSolves solver)
    (bb : Old.basis n (prior n z x).2 (prior n z x).2.1 = B)
    (al : Alike (prior n z x).2 (S₀).tape (hits (Branched.layout τ) old newer)) :
    ∃ V₁ V₂, Correction solver (S₀) (prior n z x).2 W ((S₀).changed p).card
      (hits (Branched.layout τ) old newer) G D V₁ V₂ := by
  obtain ⟨α,q,A₀,B₀,g,_⟩ := a.lower.low.board
  have t := g.prepared o a.lower.low.small
  have v₀ := first_rows (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have f₀ := raised_colors (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have w₀ := raised_normal e b g
  have d₁ := tinted (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have y := t.overall (t.gathered v₀ iss h f₀ w₀ d₁ (increase g) a.update.move a.lines)
  have q₀ := active_size a.lower.showAt a.lower.bound a.lower.head g t
  have l₀ := t.ledger_size v₀ h f₀ w₀ d₁ (increase g) q₀
  have l₁ : 74 * (S₀).run.changed.card ≤ 148 * ((S₀).changed p).card := by
    have := g.changed
    omega
  rw [changes_exact g] at y
  have k₀ := a.refresh.newBasis
  rw [← bb] at k₀
  have k₁ := pulls_full k₀
  obtain ⟨_,_,_,p,_⟩ := t.kept
  have f := (earlier_orderly e b).1
  have r := orderly p.taped t.size
  obtain ⟨V₁,V₂,r₁,r₂,z₁,z₂,u₁,u₂,d₂⟩ := y.replaced al f r k₁
  exact ⟨V₁,V₂,r₁,r₂,l₀.mono (Nat.mul_le_mul_left _ l₁) (Nat.mul_le_mul_left _ l₁),
    ⟨r₁,r₂,z₁,z₂,a.lines,color_block e a.update.move⟩,z₁,z₂,u₁,u₂,d₂⟩

end NR15.Shoal

