import NR15.Port.Entries

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Spine


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {S Z : Type} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs}

/-- The high band supplies a sorted solution with all marks up to date. -/
structure Initial (t : Stage F) (V : t.Snapshot) (u : Port.Data F) (n : ℕ) : Prop where
  ready : Port.Ready t V V.live u
  sorted : Canopy.Sorted u.1.2.2.1.width u.1.2.2.1.old
  tiny : V.live.card ≤ n*radius t
  past : ∃ B, Prefix t.array.matrix t.charge t.first V B
  clear : Summit.Clear t V
  monochrome : Port.Monochrome u

theorem Initial.aligned (a : Initial t V u n) : V.marks = V.chosen :=
  congrArg (fun U : t.Snapshot => U.marks) a.clear.1

structure Begin (F : Type) [Field F] [DecidableEq F] (n : ℕ) where
  t : Stage F
  V : t.Snapshot
  u : Port.Data F
  good : Initial t V u n

def Ended (t : Stage F) (V : t.Snapshot) (u : Port.Data F) : Prop :=
  ∃ W S₀ C, Port.Ready t W S₀ u ∧ W.live = V.live ∧
    Prefix t.array.matrix t.charge V W C

/-- Only `pack` is supplied to the algorithm. -/
structure Loop (F : Type) [Field F] [DecidableEq F] (S X : Type) where
  pack : S → X
  start : Stage F → Port.Data F → S
  finish : Stage F → S → Port.Data F
  run : Stage F → S → S
  valid : Stage F → S → Prop
  peek : (t : Stage F) → S → t.Snapshot
  stored : (t : Stage F) → S → Selection t.pairs
  potential : Stage F → S → ℕ
  fuel : Stage F → S → ℕ
  factor : Stage F → ℕ


namespace Loop
variable (r : Loop F S Z)

def wide (t : Stage F) (s : S) : Prop :=
  cutoff (radius t) < (r.peek t s).live.card

def via (p : Port.Entries F δ) : Engine F S Z where
  pack := r.pack
  start t x := r.start t (p.start t x)
  finish t s := p.finish t (r.finish t s)
  run := r.run
  valid := r.valid
  peek := r.peek
  stored := r.stored
  potential := r.potential
  fuel := r.fuel
  factor := r.factor

structure Works (n : ℕ) : Prop where
  factor : ∀ t, 0 < r.factor t
  begins : ∀ t V u, Initial t V u n →
    r.valid t (r.start t u) ∧ r.peek t (r.start t u) = V ∧
    r.stored t (r.start t u) = V.chosen ∧
    r.potential t (r.start t u) ≤ radius t*radius t*radius t
  follows : ∀ t s, r.valid t s → r.wide t s →
    r.valid t (r.run t s) ∧
    ∃ m, Next t (r.factor t) (r.peek t s) (r.stored t s)
      (r.peek t (r.run t s)) (r.stored t (r.run t s)) m ∧
      r.fuel t s + r.potential t (r.run t s) ≤ r.potential t s + m
  holds : ∀ t s, r.valid t s → ¬r.wide t s → r.run t s = s ∧ r.fuel t s = 0
  ends : ∀ t s, r.valid t s → ¬r.wide t s → Ended t (r.peek t s) (r.finish t s)

end Loop


end NR15.Spine
