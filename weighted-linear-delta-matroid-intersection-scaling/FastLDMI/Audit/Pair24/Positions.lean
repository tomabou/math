import FastLDMI.Audit.Pair24.Replies
import FastLDMI.Execution.Recording.Bill

/-! # Each position retains the original response and accounts for its own savings -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.ChargePairs
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open ServiceSteps
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 440000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q : Roster.Transcript n x y K}

variable {w : List (Recording.Datum K)} {u v : List Token}
    {l : List (Detail n x y K)}

structure At (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ)
    (d : Recording.Datum K) (i j : Token) (b : Detail n x y K) : Prop where
  recorded : Recording.Fee a test n x y d i.ticks
  refines : Movement.Refines j i
  before : b.answer = Movement.observe i
  after : b.answer = Movement.observe j
  positive : 0 < j.ticks
  all : Exact a test n x y b.code
  paid : ((replay a test n x y b.code).map ticks).sum = j.ticks
  closed : ((replay a test n x y b.code).map ticks).sum + (i.ticks-j.ticks) = i.ticks

/-- Simultaneous alignment, preserving order, multiplicity and block boundaries.
No pairing by equality of monetary amounts or returned values. -/
inductive Positions (a : IntegerAlgorithm) (test : ZeroOracle z) (n x y : ℕ) :
    List (Recording.Datum K) → List Token → List Token → List (Detail n x y K) → Prop
  | nil : Positions a test n x y [] [] [] []
  | cons {d i j b w u v l} :
      At a test n x y d i j b → Positions a test n x y w u v l →
      Positions a test n x y (d::w) (i::u) (j::v) (b::l)

theorem assemble (h : List.Forall₂ Movement.Refines v u)
    (p : ∀ j ∈ v, 0 < j.ticks)
    (g : Recording.Bill a test n x y w (u.map Token.ticks))
    (f : l.map ResultBlock.answer = u.map Movement.observe)
    (k : l.map (unitCost a test n x y) = v.map Token.ticks) :
    Positions a test n x y w u v l := by
  unfold Recording.Bill at g
  induction h generalizing w l with
  | nil =>
    cases g
    cases l with
    | nil => exact .nil
    | cons b l => cases f
  | @cons j i js is' rel _ ih =>
    simp only [List.map_cons] at g
    cases g with
    | cons h₁ h₂ =>
      cases l with
      | nil => cases f
      | cons b l =>
        simp only [List.map_cons,List.cons.injEq] at f k
        have e : ((replay a test n x y b.code).map ticks).sum = j.ticks :=
          (congrArg List.sum (costs a test n x y b.code)).trans k.1
        refine .cons ⟨h₁,rel,f.1,f.1.trans rel.value.symm,p j List.mem_cons_self,
          replay_exact _ _ _ _ _ _,e,?_⟩
          (ih (fun z hz => p z (List.mem_cons_of_mem _ hz)) h₂ f.2 k.2)
        exact (congrArg (· + (i.ticks-j.ticks)) e).trans (Nat.add_sub_of_le rel.cost)

theorem roster_fees (a : IntegerAlgorithm) (test : ZeroOracle z)
    (q : Roster.Transcript n x y K) :
    (Roster.tokens a test n x y q).map Token.ticks = q.map (Roster.charge a test n x y) := by
  letI := test.equality
  simp only [Roster.tokens,List.map_map,Roster.charge]
  exact congrArg (fun f => q.map f) (funext (Roster.price _ _))

theorem itemize (e : Evaluates a test J s r) (g : Roster.Executes a test J t q)
    (h : Recording.Bill a test n x y w (q.map (Roster.charge a test n x y))) :
    Positions a test n x y w (Roster.tokens a test n x y q) (Movement.tokens a test n x y q)
      (elaborate a test n x y q) := by
  have b := Movement.receipt e g
  have d := integrated e g
  rw [← roster_fees] at h
  exact assemble b.every b.observed.paid h d.replies d.prices

end
end FastLDMI.ChargePairs
