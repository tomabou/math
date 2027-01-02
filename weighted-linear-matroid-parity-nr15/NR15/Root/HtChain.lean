import NR15.Root.HtSchedule

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Guard
open scoped symmDiff
open NR15.Control
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {S X Y Z : Type}
  {g h i j m n k d : ℕ} {μ δ σ : ℝ}
variable {t : Stage F} {s s' : S} {p : I → S} {u : I → Stage F}

namespace System
open NR15.Control.Machine (Loc Arg increment fixed_adapt)
variable (a : System F S X) {x : Loc F S}


def changed (t : Stage F) (s : S) (g : ℕ) :=
  (a.read t s).chosen ∆ (a.read t (a.ask t s g).2).chosen

inductive Chain (a : System F S X) (t : Stage F) : S → ℕ → S → List ℕ → List (Selection t.pairs) → ℝ → Prop where
  | last {s : S} {g : ℕ} (u : a.allowed t s g) (p : 0 < g) (q : g ≤ t.rows)
      (e : (a.ask t s g).1 < g ∨ t.rows ≤ 2*g) :
      a.Chain t s g (a.ask t s g).2 [g] [a.changed t s g] (a.bill t s g)
  | more {s y : S} {g : ℕ} {l : List ℕ} {ds : List (Selection t.pairs)} {c : ℝ}
      (u : a.allowed t s g) (p : 0 < g) (q : g ≤ t.rows)
      (e : (a.ask t s g).1 = g) (b : 2*g < t.rows)
      (tail : a.Chain t (a.ask t s g).2 (2*g) y l ds c) :
      a.Chain t s g y (g::l) (a.changed t s g :: ds) (a.bill t s g + c)

variable {a} {l : List ℕ} {ds : List (Selection t.pairs)} {c : ℝ}

theorem Chain.out (z : a.Chain t s g s' l ds c) :
    a.ok t s' ∧ (a.read t s').dual = (a.read t s).dual ∧
    Root.Rounds t.array.matrix t.charge (a.read t s).dual (a.read t s).chosen
      (a.read t s).live g (a.read t s').chosen (a.read t s').live l ds := by
  induction z with
  | last u p q e =>
    obtain ⟨x,_,y,v⟩ := a.move _ _ _ u.1 (u.2.room p q) p q
    exact ⟨x,y,.last v e⟩
  | more u p q e _ _ ih =>
    obtain ⟨_,_,y,v⟩ := a.move _ _ _ u.1 (u.2.room p q) p q
    obtain ⟨h,k,m⟩ := ih
    rw [e] at v
    rw [y] at m
    exact ⟨h,k.trans y,.more v m⟩

theorem Chain.reserve (z : a.Chain t s g s' l ds c) {w : S → ℝ} {f : ℕ → ℝ} {p : ℝ}
    (cost : ∀ x j, a.allowed t x j → 0 < j → j ≤ t.rows →
      a.bill t x j + w (a.ask t x j).2 ≤ w x + f j + p*(a.changed t x j).card) :
    c + w s' ≤ w s + (l.map f).sum + p*lengths ds := by
  induction z with
  | @last s g u y v _ =>
    change _ ≤ _ + (f g+0) + p*((↑((a.changed t s g).card+0:ℕ)):ℝ)
    simpa using cost s g u y v
  | @more s y g l ds c u v k _ _ _ ih =>
    change _ ≤ _ + (f g + (l.map f).sum) + p*((↑((a.changed t s g).card+lengths ds:ℕ)):ℝ)
    push_cast
    linarith only [ih,cost s g u v k]


theorem Chain.clock (z : a.Chain t s g s' l ds c) :
    a.tick s' = a.tick s + l.length ∧ (l.length:ℝ) ≤ Cost.roots l ∧ 1 ≤ l.length := by
  induction z with
  | last u p q e =>
    have l := (a.move _ _ _ u.1 (u.2.room p q) p q).2.1
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,Cost.roots_cons,
      Cost.roots_nil,add_zero]
    exact ⟨l,Real.one_le_sqrt.mpr (by exact_mod_cast p),le_rfl⟩
  | @more s y g l ds c u p q e h tail ih =>
    have l₀ := (a.move _ _ _ u.1 (u.2.room p q) p q).2.1
    rw [Cost.roots_cons,List.length_cons,Nat.cast_succ]
    refine ⟨by omega,?_,by omega⟩
    rw [add_comm]
    exact add_le_add (Real.one_le_sqrt.mpr (by exact_mod_cast p)) ih.2.1

end System
end Guard
end NR15.Root.High
