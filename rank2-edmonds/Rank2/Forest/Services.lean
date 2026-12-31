import Rank2.Forest.Admitted
import Rank2.OnlineDelay.Contract
import Rank2.OnlineBristle.Available
import Rank2.OnlineFeed.Supply
import Rank2.Forest.Price
import Rank2.Forest.Boxes

/-! Uniform cost constants, and the discrete shape chosen for one
fixed-rank search. All height polynomials are independent of that
shape. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Epoch
open Internal Space Meso Meso.Delay Code Run Circuit Polynomial

structure Design (m n p : ℕ) where
  single : Bool
  gap : ℕ
  block : ℕ
  step : ℕ
  w : ℕ
  dense : ℕ
  H : ℕ
  rate : ℕ
  terms : Tariffs.Terms single m gap block step w dense H rate
  left : n ≤ 4*width m
  right : p ≤ 4*width m
  chips : Option (OnlineDelay.Chips m block step w dense H)

variable {m n p d : ℕ}

namespace Design
variable (j : Design m n p)

def limit := Tariffs.cap m j.gap

theorem room : Room m n p j.block j.step j.w j.H :=
  ⟨j.left,j.right,j.terms.pos.trans_le j.terms.band,j.terms.narrow,j.terms.bound,j.terms.cycle⟩

theorem pos : 0 < j.block := j.room.pos.trans_le j.room.depth

theorem cap : j.limit ≤ 8*m+1 :=
  Nat.add_le_add_right (Nat.div_le_self ..) _

theorem full (h : j.single = true) : m ≤ j.limit := by
  rw [limit,Tariffs.cap,j.terms.one h,Nat.div_one]
  omega

end Design

structure Rates where
  η : ℝ
  positive : 0 < η
  c : ℕ
  slow : ℝ
  accessP : ℕ[X]
  cacheP : ℕ[X]
  charges : Charges η c slow accessP
  cache : Cache.Rates accessP cacheP
  G : ℕ
  pivot : ℝ
  buildP : ℕ[X]
  basis : 0 < pivot
  feedKit : UniformMM.Config
  feeder : OnlineFeed.Solves feedKit G pivot η
  limit : Feeder.Ceiling G buildP
  panels : ℝ
  panelP : ℕ[X]
  cost : 0 < panels
  panelKit : UniformMM.Config
  select : OnlineBristle.Offers panelKit panels η panelP
  frameP : ℕ[X]
  turn : Renovate.Peak frameP
  merge : ℝ
  jumpP : ℕ[X]
  mergeP : ℕ[X]
  retryP : ℕ[X]
  gain : 0 < merge
  budget : ∀ i, Allowance.peak i jumpP mergeP ≤ retryP.eval (Allowance.envelope i)
  inner : ℝ
  innerP : ℕ[X]
  localFee : 0 < inner
  rebuild : ℝ
  avoidP : ℕ[X]
  apartP : ℕ[X]
  linear : 0 < rebuild
  driver : Option (OnlineDelay.Driver η c slow accessP)

def tests (m : ℕ) := 500000*m

def span (f : Rates) (m : ℕ) := (500003+2*(f.c+20))*width m

structure Assets (f : Rates) (d m p : ℕ) where
  hd : 15 ≤ d
  engine : Engine d m (Channel p)
  trip : Built engine (span f m) (tests m) f.η f.merge f.jumpP f.mergeP
  jobs : Inner.Catalogue d m
  ready : Inner.Uniform jobs f.inner f.η f.innerP
  wake : Rebuild.Kit d m
  refill : ℕ
  awake : Rebuild.Valid wake refill f.avoidP f.apartP
  rate : (refill:ℝ) ≤ f.rebuild*(width m:ℝ)^(1+f.η)

namespace Rates
variable (f : Rates) (j : Design m n p)

def charge := (f.c+20)*width j.block
def costAt := getW f.c j.step j.w
def part := fun i => partW f.slow f.η j.block (2*i)
def readH (t : ℕ) := f.accessP.eval (t+j.H+m)

theorem fee : 4 ≤ f.charge j :=
  (show 4 ≤ f.c+20 by omega).trans
    (Nat.le_mul_of_pos_right _ (by unfold width;omega))

theorem charge_high : f.c*width j.block ≤ f.charge j :=
  Nat.mul_le_mul_right _ (Nat.le_add_right ..)

theorem entry {s : ℕ} (hs : s ≤ j.block) : 20*width s ≤ f.charge j :=
  Nat.mul_le_mul (Nat.le_add_left ..) (by unfold width;omega)

theorem wide : f.charge j + 2 ≤ span f m := by
  have hh := j.room.narrow
  have he : width j.block ≤ 2*width m := by unfold width at *;omega
  have hx := Nat.mul_le_mul_left (f.c+20) he
  unfold charge span
  rw [Nat.add_mul 500003,mul_assoc 2]
  rw [mul_left_comm] at hx
  unfold width at *
  omega

theorem space (p : ℕ) (hp : p ≤ 4*width m) :
    Fintype.card (Palette.East m (Channel p)) ≤ span f m := by
  simp only [Palette.East,Line,Channel,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool]
  unfold span
  rw [add_mul]
  unfold width at *
  omega

def device (s : ℕ) (hs : s ≤ j.block) :=
  match f.driver, j.chips with
  | some u, some v => u.service.access v.query m n p j.block j.step s
  | _, _ => (f.charges.access m n p j.block j.step j.w j.H j.room s hs).choose

variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {s t : ℕ} {L : Matrix (Fin n) (Line m) K}
    {C : Mid m K} {R : EntryTable m p K} {a : Held m n p s K}

abbrev Service (q : Handler m n p s) (g : Gauge K) (t : ℕ)
    (a : Held m n p s K) (L : Matrix (Fin n) (Line m) K)
    (C : Mid m K) (R : EntryTable m p K) :=
  Serves q g t (f.readH j t) f.c j.block j.step j.w f.slow f.η f.accessP j.H a L C R

theorem serves (hs : s ≤ j.block) (ha : Base g t a L C R) (hm : Dense g t L C R) :
    f.Service j (f.device j s hs) g t a L C R := by
  unfold device
  split
  · rename_i u v _ _
    exact u.valid.access v.query m n p j.block j.step j.w j.H j.room v.ask s hs K g t
      a L C R ha hm
  exact (f.charges.access m n p j.block j.step j.w j.H j.room s hs).choose_spec K g t a L C R ha hm

end Rates

end Rank2.Forest.Epoch
