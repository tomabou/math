import Search

/-! # Search on arbitrary two-dimensional transfers

Use the active solver inside two activation loops. This file defines
finite search traces, proves termination and correctness, and makes
the ordering of subroutine calls explicit. A positive answer includes
an actual regular witness for the original, unshifted transfer.
-/

open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Net

variable {I F : Type*} [Field F] [DecidableEq I]
    {p q : Net I F} {S T : I → Prop} {x z : I → F} {a : Answer I F}
    {lower : Solver I F} {o k : Bool} {j : I} {grid : Finset F} {c t : F} {n : ℕ}

/-- These are the oracle calls needed to stop with a negative answer. -/
def AllAbsent (grid : Finset F) (o : Bool) (lower : Solver I F)
    (p : Net I F) (S : I → Prop) :=
  ∀ i, S i → ¬ p.Live o i → ∀ k : Bool,
    ∃ c ∈ grid, p.Legal o S i k c ∧ lower (p.probe o i k c) (p.liveSet o S) none

/-- A successful probe and a regular specialization that preserves progress. -/
structure Growth (grid : Finset F) (o : Bool) (lower : Solver I F)
    (p : Net I F) (S : I → Prop) (j : I) (k : Bool) (c : F) (x : I → F) (t : F) : Prop where
  inside : S j
  dead : ¬ p.Live o j
  param : c ∈ grid
  legal : p.Legal o S j k c
  probe : lower (p.probe o j k c) (p.liveSet o S) (some x)
  scale : t ∈ grid
  regular : p.OK (t • x)
  keep : Retain p (p.move (t • x))
  add : (p.move (t • x)).Live o j

inductive Loop (grid : Finset F) (o : Bool) (lower : Solver I F) (S : I → Prop) :
    Net I F → Answer I F → ℕ → Prop where
  | hit {p x} : lower p (p.liveSet o S) (some x) →
      Loop grid o lower S p (some x) 0
  | miss {p} : lower p (p.liveSet o S) none → AllAbsent grid o lower p S →
      Loop grid o lower S p none 0
  | grow {p j k c x t a n} : lower p (p.liveSet o S) none →
      Growth grid o lower p S j k c x t →
      Loop grid o lower S (p.move (t • x)) a n →
      Loop grid o lower S p (a.map (t • x + ·)) (n+1)

theorem Growth.ready (g : Growth grid o lower p S j k c x t)
    (r : p.Ready o S) : (p.move (t • x)).Ready o S :=
  fun h i hi => g.keep.1 i (r h i hi)

theorem Retain.live (h : Retain p q) (i : I) (ho : p.Live o i) : q.Live o i := by
  cases o
  · exact h.1 i ho
  · exact h.2 i ho

variable [Fintype I]

def dormant (p : Net I F) (o : Bool) (S : I → Prop) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => S i ∧ ¬ p.Live o i)

theorem dormant_mem : j ∈ p.dormant o S ↔ S j ∧ ¬ p.Live o j := by
  classical
  simp [dormant]

theorem Growth.decrease (g : Growth grid o lower p S j k c x t) :
    ((p.move (t • x)).dormant o S).card < (p.dormant o S).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_def]
  constructor
  · intro i hi
    obtain ⟨si,de⟩ := dormant_mem.mp hi
    exact dormant_mem.mpr ⟨si,fun v => de (g.keep.live i v)⟩
  · intro back
    exact (dormant_mem.mp (back (dormant_mem.mpr ⟨g.inside,g.dead⟩))).2 g.add

theorem loop_bound (run : Loop grid o lower S p a n) : n ≤ Fintype.card I := by
  apply Nat.le_trans _ (Finset.card_le_univ (p.dormant o S))
  induction run with
  | hit | miss => exact Nat.zero_le _
  | grow _ g _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih g.decrease)

theorem loop_total (big : gridLimit I < grid.card) (o : Bool)
    (h : SolvesOn lower (fun p T => p.Target o T)) (ready : p.Ready o S) :
    ∃ a n, Loop grid o lower S p a n := by
  classical
  suffices aux : ∀ d, ∀ p : Net I F, p.Ready o S → (p.dormant o S).card ≤ d →
      ∃ a n, Loop grid o lower S p a n from aux _ p ready (Nat.le_refl _)
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro r rr le
    have target := restricted_target rr
    by_cases res : r.N (r.liveSet o S)
    · obtain ⟨x,hx⟩ := h.present target res
      exact ⟨_,_,.hit hx⟩
    have check := h.absent target res
    by_cases found : ∃ i k c, S i ∧ ¬ r.Live o i ∧ c ∈ grid ∧ r.Legal o S i k c ∧
        (r.probe o i k c).N (r.liveSet o S)
    · obtain ⟨i,k,c,si,ni,cg,legal,nz⟩ := found
      obtain ⟨x,answer⟩ := h.present legal.2 nz
      have hx : On (r.liveSet o S) x ∧ (r.probe o i k c).ScalarTest x :=
        h.sound _ _ legal.2 _ answer
      obtain ⟨t,tg,_,reg,_,keep,add,_⟩ := grid_probe big res ni legal.1 hx.1 hx.2
      have g : Growth grid o lower r S i k c x t :=
        ⟨si,ni,cg,legal,answer,tg,reg,keep,add⟩
      obtain ⟨a,n,run⟩ := ih _ (lt_of_lt_of_le g.decrease le)
        (r.move (t • x)) (g.ready rr) (Nat.le_refl _)
      exact ⟨_,_,.grow check g run⟩
    · refine ⟨_,_,.miss check ?_⟩
      intro i si ni k
      obtain ⟨c,cg,legal⟩ := grid_legal big rr i k
      exact ⟨c,cg,legal,h.absent legal.2
        (fun nz => found ⟨i,k,c,si,ni,cg,legal,nz⟩)⟩

variable [Infinite F]

theorem loop_correct (h : SolvesOn lower (fun p T => p.Target o T))
    (ready : p.Ready o S) (run : Loop grid o lower S p a n) : p.Correct S a := by
  induction run with
  | @hit p x check =>
    obtain ⟨on,ok⟩ := (show On (p.liveSet o S) x ∧ p.ScalarTest x from
      h.sound _ _ (restricted_target ready) _ check)
    exact ⟨on.mono (fun _ a => a.1),ok⟩
  | @miss p check miss =>
    have res : ¬ p.N (p.liveSet o S) := h.sound _ _ (restricted_target ready) _ check
    intro n
    obtain ⟨j,k,sj,nj,nz⟩ := probe_necessary n res
    obtain ⟨c,_,legal,u⟩ := miss j sj nj k
    exact (h.sound _ _ legal.2 _ u) (nz c legal.1)
  | @grow p j k c x t a n check g _ ih =>
    have res : ¬ p.N (p.liveSet o S) := h.sound _ _ (restricted_target ready) _ check
    have hx : On (p.liveSet o S) x ∧ (p.probe o j k c).ScalarTest x :=
      h.sound _ _ g.legal.2 _ g.probe
    exact (ih (g.ready ready)).lift (fun _ a => a.1) res (hx.1.smul t) g.regular

def loopSolver (grid : Finset F) (o : Bool) (lower : Solver I F) : Solver I F :=
  fun p S a => ∃ n, Loop grid o lower S p a n

theorem loopSolves (big : gridLimit I < grid.card) (o : Bool)
    (h : SolvesOn lower (fun p T => p.Target o T)) :
    SolvesOn (loopSolver grid o lower) (fun p S => p.Ready o S) where
  total _ _ r := loop_total big o h r
  sound := by
    rintro p S ready a ⟨n,run⟩
    exact loop_correct h ready run

def outputSolver (grid : Finset F) : Solver I F := loopSolver grid true (baseSolver grid)
def solver (grid : Finset F) : Solver I F := loopSolver grid false (outputSolver grid)

theorem outputSolves (big : gridLimit I < grid.card) :
    SolvesOn (outputSolver grid : Solver I F) (fun p S => p.Target false S) := by
  have h := loopSolves big true (baseSolves big)
  exact ⟨fun p S r => h.total p S (fun _ => r.1),
    fun p S r => h.sound p S (fun _ => r.1)⟩

theorem solves (big : gridLimit I < grid.card) :
    SolvesOn (solver grid : Solver I F) (fun _ _ => True) := by
  have h := loopSolves big false (outputSolves big)
  exact ⟨fun p S _ => h.total p S (fun e => by contradiction),
    fun p S _ => h.sound p S (fun e => by contradiction)⟩

/-- The solver terminates, every returned point has the requested support
and is a regular nonzero witness, and failure is equivalent to vanishing
at every regular point on the requested support. -/
theorem transfer_search (big : gridLimit I < grid.card) (p : Net I F) (S : I → Prop) :
    (∃ a, solver grid p S a) ∧
    (∀ x, solver grid p S (some x) → On S x ∧ p.OK x ∧ p.h x ≠ 0) ∧
    (solver grid p S none ↔ ∀ x, On S x → p.OK x → p.h x = 0) := by
  have h := solves big
  refine ⟨h.total _ _ trivial,fun _ u => h.sound _ _ trivial _ u,?_,?_⟩
  · intro fail x on ok
    exact p.vanishes (h.sound _ _ trivial _ fail) on ok
  · intro zero
    apply h.absent trivial
    rintro ⟨x,on,ok,ne⟩
    exact ne (zero x on ok)

end SymbolicRank.Net

#print axioms SymbolicRank.Net.active_length
#print axioms SymbolicRank.Net.loop_bound
#print axioms SymbolicRank.Net.transfer_search

