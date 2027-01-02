import NR15.Jetty.Gather
import NR15.Tier.NeCorrected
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


open NR15.Jetty
set_option maxHeartbeats 1700000

def Stable (f g : Replace.Packet F) (d : ℕ) (owner : Fin n → Fin n) (μ : Fin n → Prop)
    (G : Matrix (Fin n) (Fin n) F) (low high : Fin n → ℤ) :=
  ∀ k j o i, Gap f (rowBits n d) μ (Review.tollAt owner μ i) k j o i →
    Land f g G low high k

theorem Material.stable
    (a : Material τ A c L J l z x (S₀) labels solver X W u B ν G D)
    (e : Bar.File τ z x d)
    (b : Holds A w L J S (Branched.layout τ) d v l x)
    (o : Observe J (chosen p old) (chosen p newer))
    (iss : Issuer F) (h : HotSolves solver)
    (lo : leafValues n (prior n z x).1 = leafValues n x) :
    Stable (S₀).tape ((S₀).changes solver).2.1 d u.owner (hits (Branched.layout τ) old newer)
      G (leafValues n x) (leafValues n ((S₀).changes solver).1) := by
  obtain ⟨α,q,A₀,B₀,g,_⟩ := a.lower.low.board
  have t := g.prepared o a.lower.low.small
  have v₀ := first_rows (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have f₀ := raised_colors (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have w₀ := raised_normal e b g
  have d₁ := tinted (H:=H) (v:=v) (old:=old) (newer:=newer) e
  have pin : ∀ i : Fin n, (S₀).run.heads i.val = (u.owner i).val := by
    intro i
    have p := a.lower.showAt
    rw [← p.owner]
    exact p.proper i
  have y := t.stable v₀ iss h f₀ w₀ d₁ (increase g) a.lines pin
  rw [changes_exact g,f₀] at y
  intro k j o i v
  rw [← lo]
  exact y.keep k j o i (Nat.zero_le _) (by rw [Nat.zero_add];exact v.good) v


end NR15.Shoal
