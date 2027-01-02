import NR15.Tier.NrDay
import NR15.Flag.RouteGood
import NR15.Flag.StackPlan
import NR15.Route.Step
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Route

open NR53 NR53.Snapshot NR53.Branched NR53.Forest NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset NR15.Stairs NR15.Root.Cargo NR15.Tune NR15.Terrain NR15.Ride
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phase NR53.Substitute.Pool NR15.Boundary NR15.Anchor NR15.Payments
open NR15.Tenure NR15.Ages NR15.Spine
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j i l m w e : ℕ} {a : Design} {p : Tools F δ}
  {V W : t.Snapshot} {X Y Z K J : Selection t.pairs} {S₀ : Selection t.rows}
  {b : Port.Book F} {h : Pitch} {c : Mem ℕ} {y : Bunch F} {u : Port.Data F}
local notation "R" => radius t
local notation "P" => a.P (radius t)
local notation "H" => a.H (radius t)
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

variable {s r : Row F}
local notation "λ₀" => pitch a t s.w s.d
local notation "V₀" => shadow t s.b K
local notation "X₀" => (Port.view t s.b).chosen
local notation "S₁" => (Port.view t s.b).live
local notation "z₀" => history t s K
local notation "J₀" => index a t s
local notation "B₀" => bid a t s.w

open NR15.Root.Solo NR15.Root.Solo.Relaunch NR15.Stairs.Gangway
variable {ts : ι → Stage F} {ss rs : ι → Row F} {ms js : ι → ℕ} {bs : ι → Port.Book F}
  {os : ι → Direct.Storage F} {cs : ι → Mem ℕ} {ys : ι → Bunch F}
  {A₀ A₁ : Type} {x : ι → A₀} {v : ι → A₁} {T : ι → ℝ} {Q : ι → ℕ}
open NR15.Stairs.Gangway
variable {xs : ι → Data F} {z : Sheet t} {d₁ : Data F} {zs : ∀ i, Sheet (ts i)}
open NR15.Payments.Plan
variable {us : ι → Port.Data F}

/-- Semantic specification for advancing one active row. -/
def StepWon (p : Tools F δ) (a : Design) : Prop :=
  ∀ {t : Stage F} {s : Row F} {S₀ : Selection t.rows} {K : Selection t.pairs},
    Active a t s S₀ K → ∀ u : Port.Data F, ∃ z m,
      Score p a t s m ∧ Good a t z (step p a t u s) ∧
      Stack.Pays t a.n (a.f (radius t)) (a.P (radius t)) a.d a.D
        (history t s K) z s.y.2.2 (logs (step p a t u s)) m

def StepPaid (p : Tools F δ) (a : Design) : Prop :=
  ∀ {ι : Type*} {ts : ι → Stage F} {us : ι → Port.Data F} {ss : ι → Row F} {ms : ι → ℕ},
    (∀ i, Score p a (ts i) (ss i) (ms i)) →
    Paced F (fun i => Engine.packet (ts i) (us i,(ss i).pack))
      (fun i => step p a (ts i) (us i) (ss i)) (time a δ ts ms) (depth ts)

def takeStep (p : Tools F δ) (a : Design) (t : Stage F) (x : Data F) :=
  step p a t x.2.1 (Row.read x.2.2)

/-- Evidence for the potential and the charge retained by the proof.
Neither is part of the packet read by the program. -/
def Entry (p : Tools F δ) (a : Design) (t : Stage F) (z : Sheet t) (x : Data F)
    (c : Sheet t × ℕ) : Prop :=
  Score p a t (Row.read x.2.2) c.2 ∧ (Row.read x.2.2).pack = x.2.2 ∧
  Good a t c.1 (takeStep p a t x) ∧
  Stack.Pays t a.n (a.f (radius t)) (a.P (radius t)) a.d a.D
    z c.1 (logs x) (logs (takeStep p a t x)) c.2

def receiptAt (p : Tools F δ) (a : Design) (t : Stage F) (z : Sheet t) (x : Data F) :=
  if h : ∃ c, Entry p a t z x c then h.choose else (z,0)

theorem saved_receipt (h : StepWon p a)
    (g : Good a t z d₁) (v : z.ok a.n (a.P (radius t)) a.d) (q : z.wide) :
    Entry p a t z d₁ (receiptAt p a t z d₁) := by
  have r : ∃ c, Entry p a t z d₁ c := by
    obtain ⟨u,s,S,K,rfl,rfl,active⟩ := g.active v q
    obtain ⟨z',m,f,w,e⟩ := h active u
    refine ⟨(z',m),?_⟩
    simp only [Entry,takeStep,hot,Row.round]
    exact ⟨f,trivial,w,e⟩
  rw [receiptAt,dite_eq_left r]
  exact r.choose_spec

def march (p : Tools F δ) (a : Design) (t : Stage F) (z : Sheet t) (x : Data F) :=
  let c := receiptAt p a t z x
  if broad t x then ((c.1,takeStep p a t x),c.2) else ((z,x),0)

def plan (p : Tools F δ) (a : Design) : Plan F (Data F) where
  n := a.n
  p t := a.P (radius t)
  f t := a.f (radius t)
  d := a.d
  D := a.D
  initial := start a
  advance := march p a
  finish := finish p a
  good := Good a

theorem plan_checked (h : StepWon p a) : (plan p a).Checked logs where
  start _ _ _ e := (Startable.initial (a:=a) e).start
  day t z x u q := by
    have g : Good a t z x := u.2
    have e := saved_receipt h g u.1 q
    dsimp only [plan,march]
    rw [ite_eq_left (g.broad_iff.mpr q)]
    exact ⟨e.2.2.1,e.2.2.2⟩
  still t z x u q := by
    have g : Good a t z x := u.2
    exact ite_eq_right (mt g.broad_iff.mp q)
  finish _ _ _ u q := Good.ended p u.2 u.1 q

end NR15.Route
