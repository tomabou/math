import NR53.PrismWire
import NR53.CurlewResume

/-! The clock, group representative and direction table supply the exact price for a physical lookup, without copying an axis array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
variable {a₇ : PriceIndex} {p₇ : PriceClock} {g₇ : GroupPanel F}

def charges (a : PriceIndex) (p : PriceClock) (g : GroupPanel F) : Scope.Tariff F :=
  (p.1,p.2.1,a.1.1,g.2)

theorem charges_read (u : CountsFor w a₇) (d : PanelFor w a₇ g₇) (p : PriceClock)
    (i : Fin n) : assessed (charges a₇ p g₇) p.2.2 i.val = readQuote a₇ p i.val := by
  have s := d.active i
  simp only [assessed,charges,adjustPair,readQuote,groupPrice,u.1.key,s,statusAt,statusCard]
  have h := u.slope i
  rw [h]
  by_cases l : w.guide.stage.level i = 1
  · simp [l,signedAt]
    split <;> omega
  by_cases k : w.guide.stage.level i = 2
  · simp [k,signedAt]
    split <;> omega
  simp [l,k,signedAt]
  split <;> omega

theorem fixed_charges {u : X → PriceIndex} {q : X → PriceClock} {h : X → GroupPanel F}
    (a : Fixed F u) (b : Fixed F q) (d : Fixed F h) :
    Fixed F (fun x => charges (u x) (q x) (h x)) :=
  b.fst.asInt.pair (b.snd.fst.pair (a.fst.fst.pair d.snd))

def atTime (v : Continuation F) (t : ℕ) :=
  charges (scopeOf v) (tickClock v.2.2.2.2.1 t) v.2.2.2.2.2

theorem fixed_atTime {v : X → Continuation F} {t : X → ℕ}
    (h : Fixed F v) (l : Fixed F t) : Fixed F (fun x => atTime (v x) (t x)) :=
  fixed_charges (h.snd.fst.fst.fst.pair h.fst.fst)
    (fixed_tickClock h.snd.snd.snd.snd.fst l) h.snd.snd.snd.snd.snd

theorem Carries.at_price (a : Carries w level₀ base₀ ρ₀ T₀ v₇) (i : Fin n) :
    assessed (atTime v₇ (elapsed x)) v₇.2.2.2.2.1.2.2 i.val =
      (hopBack x).1.1.1.2 i.val :=
  (charges_read a.counts a.panel (tickClock v₇.2.2.2.2.1 (elapsed x)) i).trans
    (a.prices.advance a.counts i)

/-! Attach a physical frame to the lazy quote table with a constant number of scalar operations. The price agreement is needed only at valid endpoints. -/
def pricedFrame (v : Continuation F) (f : Held.Frame F) (t n m : ℕ) (keys : Mem ℕ) :=
  ((f,atTime v t),(n,m),v.2.2.2.2.1.2.2,keys)

theorem fixed_pricedFrame {v : X → Continuation F} {f : X → Held.Frame F} {t n m : X → ℕ}
    {a : X → Mem ℕ} (h : Fixed F v) (b : Fixed F f) (l : Fixed F t)
    (j : Fixed F n) (e : Fixed F m) (r : Fixed F a) :
    Fixed F (fun x => pricedFrame (v x) (f x) (t x) (n x) (m x) (a x)) :=
  (b.pair (fixed_atTime h l)).pair ((j.pair e).pair (h.snd.snd.snd.snd.fst.snd.snd.pair r))

theorem Carries.valid_price (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    ∀ k < (hopBack x).1.1.1.1.1.1,
    assessed (atTime v₇ (elapsed x)) v₇.2.2.2.2.1.2.2 k = (hopBack x).1.1.1.2 k :=
  fun k h => a.at_price ⟨k,h.trans_eq w.state.root.data.length⟩

end NR53.Front.Look.ScanEnv
