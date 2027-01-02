import NR15.Root.HighTips
import NR15.Cedar.Unique
import NR15.Root.HighLocal
import NR15.Root.HighSize
import NR15.Mast.Resume
import NR15.Tariff.Cost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

open NR15.Flag.Ordered.Bottom.Pass.Harbor

variable {F : Type} [Field F] [DecidableEq F] {c : ℕ} {δ : ℝ} {k l : ℕ}

namespace Body
variable (v : Body F)

def scale : Mouth.Scale :=
  ((wide v.t,high v.t),Digit.height v.x,2*wide v.t*threshold v.t v.j)

def poles := Ridge.deck (Digit.width v.x) (Branched.start (warehouse v.x) 0)
def load := Balance.load v.scale v.poles

structure Valid (c : ℕ) : Prop where
  clock : v.j ≤ maxClock v.t
  clean : Mast.Clean v.x
  fresh : NR15.Flag.Renew.Fresh v.x (Study.span v.t)
  order : ∀ t, Window.Preferred (warehouse v.x) v.base t
  place : Situated v.t v.x
  tall : Meter.tall v.scale (16*threshold v.t v.j) v.poles
  point : Point c (size v.t) v.d v.K
  canonical : Cedar.Canonical (warehouse v.x)
  distinct : Cedar.Unique (warehouse v.x)
  tips : High.tips v.x

def credit (δ : ℝ) (k : ℕ) : ℝ :=
  NR15.Flag.Aux.Epoch.unit δ k (size v.t) * v.load

end Body

def allowance (δ : ℝ) (l : ℕ) (t : Stage F) (m : ℕ) : ℝ :=
  let p := size t
  NR15.Flag.Aux.Epoch.unit δ l p * ((total p * rank p + total p * radius p * m : ℕ) : ℝ)

/-- One concrete change, parameterized by arbitrary finite auxiliary registers Y. -/
structure Move (v : Body F) (Y : Type) where
  w : Body F
  a : Change v.d w.d
  mem : Y
  before : ℝ
  response : NR15.Flag.Aux.Table F → NR15.Flag.Aux.Table F
  after : NR15.Flag.Aux.Table F → ℝ

namespace Move
variable {v : Body F} {Y : Type} (m : Move v Y)
def sent := (m.w.code,m.a.log,m.mem)

structure Valid (c : ℕ) : Prop where
  stage : m.w.t = v.t
  clock : m.w.j = v.j + 1
  out : m.w.Valid c
  change : m.a.Valid

structure Bill (δ : ℝ) (k l b f : ℕ) : Prop where
  before : 1 ≤ m.before
  update : ∀ (Z : ℕ → Fin v.d.n → F) (π : NR15.Flag.Aux.Table F),
    Printed b (size v.t) m.a Z π →
    Shifted m.a Z π (m.response π) ∧ 1 ≤ m.after π ∧
    m.before + m.after π + NR15.Flag.Aux.Epoch.charge δ b (size v.t) m.a +
      m.w.credit δ k ≤ v.credit δ k + allowance δ l v.t f
end Move

structure Attempt (F : Type) [Field F] [DecidableEq F] (c : ℕ) where
  v : Body F
  g : ℕ
  o : Root.Output
  valid : v.Valid c
  room : v.j < maxClock v.t
  pos : 0 < g
  upper : g ≤ v.t.rows
  correct : Root.Correct v.t v.x g o

namespace Attempt
variable (x : Attempt F c) {Y : Type} (m : Move x.v Y)

def input := (x.v.code,x.g,x.o)
def count := (Crest.changed x.v.t x.o).card

structure Success : Prop extends m.Valid c where
  chosen : (x.v.t.read m.w.x).chosen =
    NR53.Substitute.Pool.chosen x.v.t.pairs (Crest.answer x.v.t x.v.x x.o).1
  live : (x.v.t.read m.w.x).live =
    NR53.Substitute.Pool.chosen x.v.t.rows (Crest.answer x.v.t x.v.x x.o).2
  dual : (x.v.t.read m.w.x).dual = (x.v.t.read x.v.x).dual

end Attempt

/-- Common operation interface for both the exchange and the location motion. -/
structure Performs {X D Y : Type} (v : X → Body F) (input : X → D)
    (m : ∀ x, Move (v x) Y) (δ : ℝ) (k l b : ℕ) (f : X → ℕ) : Prop where
  bill : ∀ x, (m x).Bill δ k l b (f x)
  start : Paced F input (fun x => (m x).sent) (fun x => (m x).before)
    (fun x => factor l (total (size (v x).t)))
  finish : ∀ {I : Type} (x : I → X) (Z : ∀ i, ℕ → Fin (v (x i)).d.n → F)
    (π : I → NR15.Flag.Aux.Table F), (∀ i, Printed b (size (v (x i)).t) (m (x i)).a (Z i) (π i)) →
    Paid F (fun i => (input (x i),(m (x i)).sent,π i))
      (fun i => (m (x i)).response (π i)) (fun i => (m (x i)).after (π i))

structure Opens (u : Stage F → Body F) (c : ℕ) (δ : ℝ) (k l : ℕ) : Prop where
  stage : ∀ t, (u t).t = t
  first : ∀ t : Stage F, t.read (u t).x = t.first
  clock : ∀ t, (u t).j = 0
  valid : ∀ t, (u t).Valid c
  credit : ∀ t, (u t).credit δ k ≤ reserve δ l (size t)
  start : Paid F Stage.input (fun t => (u t).code) (fun t => reserve δ l (size t))

def Available (F : Type) [Field F] [DecidableEq F] (δ : ℝ) (c b : ℕ) :=
  ∃ k l : ℕ, (∃ u : Stage F → Body F, Opens u c δ k l) ∧
  ∃ (Y : Type) (m : ∀ x : Attempt F c, Move x.v Y),
    (∀ x : Attempt F c, x.Success (m x)) ∧ Performs Attempt.v Attempt.input m δ k l b Attempt.count

end NR15.Root.High
