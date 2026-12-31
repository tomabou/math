import Rank2.CheckRank.Strategy
import Rank2.SymbolRun.Deliver
import Rank2.BudgetInt.Cost

/-! Terminating code generation given a successful finite budget.
Empty shapes are dealt with separately because their input length can
be independent of the other dimensions. -/
set_option autoImplicit false
namespace Rank2.Synth
open Rank2.Normal Pencil Polynomial

variable {n p m b w : ℕ} {full : Bool}

def select (h : Succeeds n p m full w b) : Candidate n p m :=
  (strategy n p m full w b).get (strategy_iff.mpr h)

theorem selected (h : Succeeds n p m full w b) :
    (select h).depth ≤ w ∧ Approved full (select h) b :=
  strategy_good (Option.some_get (strategy_iff.mpr h)).symm

def build (hs : Succeeds n p m full w b) : Solver n p m :=
  if n = 0 ∨ p = 0 then Grid.trivial n p m else deliver (select hs)

theorem build_simple (hs : Succeeds n p m full w b) :
    Simple (2+n+p+m) (build hs) := by
  unfold build
  split
  · exact .pair (.number (by omega)) (.mask (by omega) fun _ => .flag _)
  · exact simple _

def Answers (full : Bool) {K : Type} [Field K] (a : Data n p m K)
    (R : Run (ℕ × Support m)) (w : ℕ) : Prop :=
  R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧
    (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2 ∧ Pencil.First a R.val.2)

theorem build_correct (hs : Succeeds n p m full w b) {K : Type} [Field K] [DecidableEq K]
    (a : Data n p m K) (h : K → ℕ) :
    Answers full a ((build hs).run h a) (budget w m) := by
  unfold build
  split
  · next he =>
    obtain ⟨s,⟨hr,hw,_⟩,_,ho,hm⟩ := Grid.empty_correct he a none
    obtain ⟨hv,hc⟩ := Code.run_same (Grid.trivial n p m) h (height none) a
    unfold Answers
    rw [hv,hc,hr]
    exact ⟨rfl,hw.trans (Nat.le_add_left ..),fun _ => ⟨ho,hm,ho.first_empty he⟩⟩
  · obtain ⟨hd,ht⟩ := selected hs
    obtain ⟨hr,hw,hm⟩ := correct ht a h
    exact ⟨hr,hw.trans (budget_mono hd),hm⟩

theorem build_peak (hs : Succeeds n p m full w b) {P : ℕ[X]} (a : Data n p m ℚ)
    (hb : 0 < n → 0 < p → (inputLength a + 1)*b + 2 ≤ P.eval (inputLength a)) :
    ((build hs).run bits a).peak ≤ P.eval (inputLength a) := by
  unfold build
  split
  · next he =>
    obtain ⟨_,hr,_⟩ := Grid.empty_correct he a rational
    exact hr.2.2.trans (Nat.zero_le _)
  · next he =>
    exact (short (selected hs).2 a).trans (hb (by omega) (by omega))

def Config.Total (A : Config) :=
  ∀ (n p m : ℕ) (full : Bool), Succeeds n p m full (A.work n p m full) (A.limit n p m)

def generate (A : Config) (hA : A.Total) (n p m : ℕ) (full : Bool) : Solver n p m :=
  build (hA n p m full)

end Rank2.Synth
