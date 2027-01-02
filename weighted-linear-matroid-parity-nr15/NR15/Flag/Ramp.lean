import NR15.Flag.HearthSend
import NR15.Flag.MoorPass
import NR15.Flag.Recast
import NR15.Flag.ClockPins
import NR15.Flag.ZonePresent
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ramp
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open NR15.Root NR15.Tier Station Station.Menu
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m M n t i j k l h r o e L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {uid : Fin N → ℕ} {E : Pullback F N}
    {U : Type} {Y : Publication F N (Fin m)} {τ : Reprice.Task U N} {f : Fin m → U}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} {alt : NR53.Skew.Alt A}
    {a b : Chamber.Cell F N m} {V : Page F} {D : Stroke F N}
    {B C : Station.Node F N}

/-- Alignment of a precomputed transfer with its neighboring storage
nodes. The incoming row function need only agree on the old domain. -/
structure Fit (x : Cabinet F) (E : Pullback F N)
    (B : Station.Node F N) (a b : Chamber.Cell F N m) (C : Station.Node F N) : Prop where
  before : EqualIn B (Chamber.node x E a)
  upper : b.limit ≤ C.base
  after : C = (Chamber.node x E b).fund C.base

/-- Every emitted record is paid for at one slot in the chain. -/
structure Link (p : Level.Sound N x) (q : Fold.Slot x) (K J l i : ℕ)
    (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (B : Station.Node F N) (D : Stroke F N) (V : Page F) (C : Station.Node F N) : Prop where
  valid : Step s uid B D C
  old : Crossing.support B.list false ⊆ Zone.arms K (Ridge.rank p q)
  safe : Safe K (Ridge.rank p q) B D C
  offer : Offers s uid B D V
  demand : D.demand ≤ l
  widths : ∀ c, D.effort c ≤ J * Ridge.allot p q c i
  topics : ∀ b c e, (Station.Menu.select V b c e).1+1 ≤ J * Ridge.allot p q c i

variable (w : Fit x E B a b C)
    (g : Chamber.Stage s uid E Y τ f p q₀ K J l a b D V)
    (j₀ : Ridge.under p q q₀)
include w g in
theorem link (u : Ridge.under p q q₀) (rank : Ridge.rank p q₀ = Ridge.rank p q)
    (time : i = Ridge.start p q₀ + k) (slot : k < Ridge.width q₀) :
    Link p q K J l i s uid B D V C := by
  subst i
  refine ⟨?_,?_,?_,w.before.offers g.offer,g.demand,
    g.cost.rate u slot,g.cost.sum u slot⟩
  · rw [w.after]
    exact (w.before.step g.step).advance w.upper
  · rw [w.before.list,← rank]
    exact g.old
  rw [w.after,← rank]
  exact (w.before.safe g.safe).advance w.upper

variable {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Stroke F N}
    {W : Mem (Page F)}
structure Course (p : Level.Sound N x) (q : Fold.Slot x) (K J l n : ℕ)
    (s : Fin N → ℤ) (uid : Fin N → ℕ)
    (T₀ : ℕ → Station.Node F N) (D₀ : ℕ → Stroke F N) (W : Mem (Page F)) : Prop where
  start : Ready s (T₀ 0)
  live : Crossing.support (T₀ 0).list false ⊆ Zone.arms K (Ridge.rank p q)
  before : n ≤ Ridge.finish p q
  cost : ∀ c, #(Bundle.pool (T₀ 0).list c) ≤ 2*Ridge.rows p q c
  each : ∀ t < n, Link p q K J l t s uid (T₀ t) (D₀ t) (W t) (T₀ (t+1))
  last : ∀ t < n, 0 < t → Joined (T₀ t) (D₀ (t-1)) (D₀ t)

namespace Course
variable (v : Course p q K J l n s uid T₀ D₀ W)
include v
theorem sequence : Station.Sequence s uid n T₀ D₀ :=
  ⟨v.start,fun _ h => (v.each _ h).valid⟩

theorem reserve : Protected K (Ridge.rank p q) n T₀ D₀ :=
  ⟨v.live,fun _ h => (v.each _ h).safe,v.last⟩

theorem limits : Cloth.Limits p q J n T₀ D₀ W :=
  ⟨v.before,v.cost,fun _ h => (v.each _ h).widths,fun _ h => (v.each _ h).topics⟩

theorem offers : Presents s uid n T₀ D₀ W :=
  v.reserve.presentation v.sequence (fun _ h => (v.each _ h).offer)

theorem restrict (h : t ≤ n) : Course p q K J l t s uid T₀ D₀ W :=
  ⟨v.start,v.live,h.trans v.before,v.cost,fun _ u => v.each _ (u.trans_le h),
    fun _ u => v.last _ (u.trans_le h)⟩
end Course
end NR15.Flag.Aux.Ramp
