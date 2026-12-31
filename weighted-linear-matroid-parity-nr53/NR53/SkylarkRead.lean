import NR53.DawnQuery
import NR53.DawnRule
import NR53.VergeAway

/-! A representative's signed velocity is recoverable from two active bits of its group. -/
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

section

abbrev PriceIndex := Filing × Log.Book
abbrev PriceClock := ℕ × Mem ℤ × Mem ℤ

def groupSlope (a : PriceIndex) (k : ℕ) : ℤ :=
  if Log.member a.2 k then -1 else if Log.member a.2 (alternative a.1 k) then 1 else 0

def signedAt (i k : ℕ) (v : ℤ) := if i = k then v else 0-v

def axisSlope (a : PriceIndex) (i : ℕ) :=
  signedAt i (a.1.1 i) (groupSlope a (a.1.1 i))

def CountsFor (w : Look R x P) (a : PriceIndex) :=
  Filed w.guide.stage.pin a.1 ∧ ActiveRead w a.2

variable {a₅ : PriceIndex}

theorem CountsFor.slope (q : CountsFor w a₅) (i : Fin n) :
    groupSlope a₅ (w.guide.stage.pin i).val =
      if w.guide.stage.level i = 1 then (-1:ℤ) else if w.guide.stage.level i = 2 then 1 else 0 := by
  obtain ⟨j,d,u,l⟩ := q.1.alternate i
  simp only [groupSlope,d,q.2 _,leader_status,other_status w i j u l]

theorem CountsFor.velocity (q : CountsFor w a₅) (i : Fin n) :
    axisSlope a₅ i.val = w.guide.velocity i := by
  rw [axisSlope,q.1.key,q.slope,signedAt,w.guide.speed]
  have h := w.guide.stage.max i
  simp only [Fin.val_inj,eq_comm (a:=i)]
  split_ifs <;> omega

end

/-! Each axis has a residual. Whole groups share an affine offset which is added or subtracted according to the axis. -/
def groupPrice (a : PriceIndex) (p : PriceClock) (k : ℕ) :=
  p.2.1 k + (p.1:ℤ)*groupSlope a k

def readQuote (a : PriceIndex) (p : PriceClock) (i : ℕ) :=
  p.2.2 i + signedAt i (a.1.1 i) (groupPrice a p (a.1.1 i))

def setClock (v : Mem ℤ) : PriceClock := (0,fun _ => 0,v)
def tickClock (p : PriceClock) (ℓ : ℕ) : PriceClock := (p.1+ℓ,p.2)

def Quoted (x : Cabinet F) (n : ℕ) (a : PriceIndex) (p : PriceClock) :=
  ∀ i : Fin n, readQuote a p i.val = x.1.1.1.2 i.val

theorem first_quote (a : PriceIndex) (x : Cabinet F) (n : ℕ) :
    Quoted x n a (setClock x.1.1.1.2) := by
  intro i
  simp [readQuote,signedAt,groupPrice,setClock]

theorem tick_quote (a : PriceIndex) (p : PriceClock) (ℓ i : ℕ) :
    readQuote a (tickClock p ℓ) i = readQuote a p i + (ℓ:ℤ)*axisSlope a i := by
  simp only [readQuote,tickClock,groupPrice,Nat.cast_add,axisSlope,signedAt]
  split <;> ring

theorem Quoted.advance {a₅ : PriceIndex} {p : PriceClock}
    (h : Quoted x n a₅ p) (u : CountsFor w a₅) :
    Quoted (hopBack x) n a₅ (tickClock p (elapsed x)) := by
  intro i
  rw [tick_quote,h,u.velocity]
  exact (congrFun w.priced i).symm

end NR53.Front.Look.ScanEnv
