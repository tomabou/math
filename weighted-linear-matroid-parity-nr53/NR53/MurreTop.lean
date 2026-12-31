import NR53.SkylarkRead
import NR53.CygnetFixed
import NR53.OspreySame
import NR53.FrostPin
import NR53.RackCosts

/-! Reading a price through the group clock gives the signed price after the current event. -/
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
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {a₁ a₂ : Filing} {g₁ g₂ : Log.Book} {d : Reserve.Shelf} {A : Finset (Fin n)}
variable {a₇ b₇ : PriceIndex} {k₁ : ℕ}
variable {cfg : Reserve.Config F} {β : ℕ} {p₀ : PriceClock} {raw₀ : Mem (Pile F)}
  {mask₀ : Mem Bool}

theorem Quoted.local_entry (q : Quoted x n a₇ p₀) (g : CountsFor w a₇)
    (e : ScanSame cfg (setup x n β)) (i : Fin n) :
    localPrice cfg (true,tickClock p₀ (elapsed x),mask₀) i.val = w.price i := by
  have r : rateAt cfg.1 i.val = axisSlope a₇ i.val := by
    rw [e.rate,g.velocity]
    exact w.view.speed i
  refine Eq.trans ?_ ((q.advance g i).trans (congrFun w.priced i))
  simp only [localPrice,e.key,w.lane_head,r,readQuote,axisSlope,signedAt,groupPrice,g.1.key]
  split <;> ring

/-! Only a top entry of a pile in an opening part can contribute a nonzero coefficient. -/
def ReadsCoeff (w : Look R x P) (raw : Mem (Pile F)) :=
  ∀ i : Fin n, w.opening (w.parts.ofAxis i) → (Pile.top (raw i.val)).2.2.1 = w.peel.coeff i

theorem old_coeff (w : Look R x P) : ReadsCoeff w x.2 := by
  intro i o
  obtain ⟨t,d,r⟩ := (w.flagged i).mp ((w.flags i).mpr o)
  have h : wideAt (contact x) i.val ≠ true := fun b => by
    have z := (w.grows_iff i).mp b
    omega
  have a : rateAt (contact x) i.val ≠ 0 := by
    rw [w.view.speed,w.guide.speed]
    intro z
    have zero := (Skew.Hubs.Echo.still (b:=w.guide.stage) (i:=i)).mp z
    omega
  change 0 < (x.2 i.val).1 at d
  change (x.2 i.val).1 = elapsed x at r
  rw [← w.lane_coeff i 0]
  rw [releasedCoeff,show (setup x n 0).1 = contact x from rfl,ite_eq_right h,
    ite_eq_right a,ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨decide_eq_true d,decide_eq_true r⟩)]

def rootMask (l : Ids) : Mem Bool := overWrite (fun _ => false) (fun _ => true) l

def Header (w : Look R x P) (v : Mem Bool) :=
  ∀ i : Fin n, v i.val = true ↔ i ∈ w.openingRoots

theorem header_read (p : Log.Listed roots w.openingRoots) :
    Header w (rootMask roots) := by
  intro i
  rw [rootMask,overWrite_read,p i]
  change _ ↔ Reserve.occurs roots i.val
  by_cases a : Reserve.occurs roots i.val <;> simp [a]

end NR53.Front.Look.ScanEnv
