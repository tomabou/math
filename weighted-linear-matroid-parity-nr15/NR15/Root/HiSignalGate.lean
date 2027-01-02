import NR15.Root.HighAction
import NR15.Root.HighFull
import NR15.Root.HighExchange

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Glide
open NR15.Flag NR53.Forest NR53.Phys NR53.Phys.Uncut
section
variable {F : Type} [Field F] [DecidableEq F]
  {t : Stage F} {x : Digit.Frame F} {s : Search.Labels} {K W : Grid F} {p : Mouth.Scale}
  {j c b : ℕ} {δ : ℝ} {v : Body F}

def poles (x : Digit.Frame F) := Ridge.deck (Digit.width x) (Branched.start (warehouse x) 0)
def load (t : Stage F) (x : Digit.Frame F) (j : ℕ) :=
  Balance.load (scale t x j) (poles x)

structure March (t : Stage F) (x : Digit.Frame F) (j : ℕ) (K : Grid F) : Prop where
  active : Consent.Active t x
  marks : (t.read x).marks = (t.read x).chosen
  unique : Root.NoNeutral t.array.matrix (markedCost t.charge (t.read x).marks)
    (t.read x).dual (t.read x).chosen (t.read x).live
  big : 4096*h₀ t < (t.read x).live.card
  place : Situated t x
  tall : Meter.tall (scale t x j) (16 * threshold t j) (poles x)
  grid : Window.Stored (warehouse x) K
  room : j < maxClock t

def showAt (v : Body F) := Prune.run v.t v.x

structure Signal (F : Type) [Field F] [DecidableEq F] (c : ℕ) where
  v : Body F
  valid : v.Valid c
  room : v.j < maxClock v.t
  clear : Summit.Clear v.t (v.t.read (showAt v))
  big : 4096*h₀ v.t < (v.t.read (showAt v)).live.card

theorem prune_local (u : Situated t x) : Situated t (Prune.run t x) := by
  obtain ⟨d,h,l⟩ := u
  obtain ⟨f,w,e,_⟩ := Prune.folds t x
  refine ⟨d,h,?_⟩
  intro i a j b k m z y
  rw [w,e.metric a b]
  exact l i a j b k m z y

end
variable {F : Type} [Field F] [DecidableEq F] {c : ℕ}
namespace Signal
variable (u : Signal F c)
abbrev t := u.v.t
abbrev x := showAt u.v
abbrev pair := (u.v.K,u.v.base)

theorem ready : Snapshot.Ready u.t.array.matrix u.t.charge (u.t.read u.x) :=
  (congrArg (Snapshot.Ready _ _) u.clear.1).mpr u.clear.2.ready

theorem march : March u.t u.x u.v.j u.v.K :=
  ⟨⟨u.v.marked.after.stored,u.ready,(Nat.zero_le _).trans_lt u.big,u.v.marked.sums⟩,
    u.v.marked.marks,u.v.marked.after.unique,u.big,prune_local u.valid.place,u.valid.tall,
    u.valid.stored,u.room⟩

theorem fresh : Renew.Fresh u.x (Study.span u.t) :=
  ⟨u.valid.fresh.span,u.valid.fresh.short,u.valid.fresh.thin,u.valid.fresh.empty⟩

theorem board : Consent.Board u.t u.x (window u.t u.x) (duration u.t u.x) u.pair :=
  consent u.march.active u.march.grid u.valid.order

end Signal

end Glide
end NR15.Root.High
