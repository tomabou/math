import NR15.Wind.Sequence

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade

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
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}
open NR53.Branched.Refill NR15.Cedar

set_option quotPrecheck false

variable (v₀ : Trip τ A c L l v d old newer labels z x K M P R W H m solver y u book k t B ν G D)
local notation "X₀" => source τ z x old newer P R
local notation "s₀" => batch n d p H v old newer (Shoal.floor d y) x
local notation "out₀" => ((s₀).changes solver)
local notation "g₀" => destination ν s₀ out₀
local notation "init₀" => Descent.initial X₀ K
local notation "low₀" => bottom solver u D (Shoal.floor d y) x s₀ labels


include v₀ in
set_option maxHeartbeats 1600000 in
theorem Trip.location (iss : Issuer F) (h : HotSolves solver) :
    leafPrice n (low₀).state = leafValues n out₀.1 ∧
    readable n out₀.1 = Uncut.change (transport D u.matrix) (Old.basis n out₀.2.1 out₀.2.1.1) := by
  obtain ⟨_,_,e⟩ := v₀.job.ready
  have a := v₀.floor
  have b := a.lower.low
  have s := a.lower.desk
  obtain ⟨α,Q,B₀,D₀,t,v⟩ := b.board
  obtain ⟨w,β,P₁,A₁,G₁,C₁,O,y₁⟩ := t.hot_renewed e.observe b.small iss h
  obtain ⟨_,z₁⟩ := v.linked t y₁
  have eq := (prior_clean a.lower.showAt v₀.books s (a.lower.showAt.equate e.rows)
    (Shoal.route v₀.map v₀.job.plain)).1
  rw [eq,Gauge.relabel_one] at z₁
  have ge : G₁ = G := funext fun i => Review.line_eq (y₁.joined.rows i) (a.lines i)
  obtain ⟨_,k₀⟩ := z₁.kept
  have chart := z₁.chart
  rw [z₁.shift.pull.change,ge,←a.refresh.newBasis.change] at chart
  refine ⟨?_,?_⟩
  · obtain ⟨γ,g⟩ := z₁.post y₁.joined.sites s.roots s.separate
    have w₁ : shade n (Shoal.floor d y) = rowBits n d := by rw [a.lower.showAt.equate e.rows,row_bits,e.rows]
    have x₁ := posted_direct w ((v.tint y₁).trans w₁)
    have y₂ := g.tiled (out:=out₀) e.bound y₁.sound x₁
    have same : Recording.label ν = Recording.label τ := by
      funext i
      simp only [Recording.label,Reprice.Task.name,Reprice.Task.snd,a.target.place]
    obtain ⟨_,_,q⟩ := y₂.realized g same a.target.charged e.label
    exact q.leaf
  exact chart


end NR15.Regrade
