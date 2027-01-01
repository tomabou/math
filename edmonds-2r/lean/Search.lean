import Grid

/-! # Finite search traces for active transfers

A trace records the result (none or a regular witness) and the number
of changes of centre. All local acceptance, rejection and motion tests
use finite grids. The proof covers every choice among successful moves.
-/

open RankTwo.Interaction
set_option autoImplicit false
noncomputable section
namespace SymbolicRank.Net

variable {I F : Type*} [Field F]

abbrev Answer (I F : Type*) := Option (I → F)
abbrev Solver (I F : Type*) [Field F] := Net I F → (I → Prop) → Answer I F → Prop

def Correct (p : Net I F) (T : I → Prop) : Answer I F → Prop
  | none => ¬ p.N T
  | some x => On T x ∧ p.ScalarTest x

structure SolvesOn (solve : Solver I F) (req : Net I F → (I → Prop) → Prop) : Prop where
  total : ∀ p T, req p T → ∃ a, solve p T a
  sound : ∀ p T, req p T → ∀ a, solve p T a → p.Correct T a

variable {p q : Net I F} {S T : I → Prop} {x : I → F} {a : Answer I F}
    {solve : Solver I F} {req : Net I F → (I → Prop) → Prop}

theorem SolvesOn.present (h : SolvesOn solve req) (r : req p T) (n : p.N T) :
    ∃ x, solve p T (some x) := by
  obtain ⟨_|x,t⟩ := h.total p T r
  · exact ((h.sound p T r _ t) n).elim
  · exact ⟨x,t⟩

theorem SolvesOn.absent (h : SolvesOn solve req) (r : req p T) (n : ¬ p.N T) :
    solve p T none := by
  obtain ⟨_|x,t⟩ := h.total p T r
  · exact t
  · have u : On T x ∧ p.ScalarTest x := h.sound p T r _ t
    exact (n ⟨x,u⟩).elim

theorem Correct.lift (sub : ∀ ⦃i⦄, T i → S i) (zero : ¬ p.N T) (on : On T x)
    (ok : p.OK x) (h : (p.move x).Correct S a) :
    p.Correct S (a.map (x + ·)) := by
  cases a with
  | none => exact fun n => h ((move_correct sub zero on ok).mp n)
  | some y =>
    obtain ⟨oy,py,ny⟩ := (show On S y ∧ (p.move x).ScalarTest y from h)
    refine ⟨(on.mono sub).add oy,(OK_move ok y).mp py,?_⟩
    rwa [h_move ok py,p.vanishes zero on ok,zero_add]

variable [DecidableEq I] {grid : Finset F} {A W : List I}

/-- A positive small scalar test. -/
def Hit (grid : Finset F) (A : List I) (p : Net I F) (x : I → F) :=
  ∃ W : List I, W.Nodup ∧ W ⊆ A ∧ W.length ≤ 5 ∧
    GridPoint grid (support W) x ∧ p.ScalarTest x

/-- A regular motion that keeps all existing interactions and activity
and adds a new directed interaction. -/
def Up (grid : Finset F) (A : List I) (p : Net I F) (z : I → F) :=
  ∃ (W : List I) (i j : I), (i :: j :: W).Nodup ∧ i :: j :: W ⊆ A ∧ W.length ≤ 3 ∧
    p.H i j = 0 ∧ GridPoint grid (support W) z ∧ p.Guard z ∧ p.EdgeTest i j z

inductive ActiveRun (grid : Finset F) (A : List I) :
    Net I F → Answer I F → ℕ → Prop where
  | hit {p x} : Hit grid A p x → ActiveRun grid A p (some x) 0
  | miss {p} : (¬ ∃ x, Hit grid A p x) → (¬ ∃ z, Up grid A p z) →
      ActiveRun grid A p none 0
  | shift {p a n z} : (¬ ∃ x, Hit grid A p x) → Up grid A p z →
      ActiveRun grid A (p.move z) a n →
      ActiveRun grid A p (a.map (z + ·)) (n+1)

theorem Up.active (step : Up grid A p x) (ha : p.Active) : (p.move x).Active := by
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := step
  have keep := preserve_retain guard.1
  exact ⟨fun i => keep.1 i (ha.1 i),fun i => keep.2 i (ha.2 i)⟩

theorem Up.increase (step : Up grid A p x) : Increase A p.E (p.move x).E := by
  obtain ⟨W,i,j,nd,sub,_,old,_,g,_,add⟩ := step
  have ne : i ≠ j := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  constructor
  · intro u _ v _ _ nz
    exact ((p.move x).E_nil _ _).mpr (g.2 (u,v) ((p.E_nil _ _).mp nz)).2
  · exact ⟨i,sub (by simp),j,sub (by simp),ne,
      by simp [old],((p.move x).E_nil _ _).mpr add⟩

theorem active_length {n : ℕ} (nd : A.Nodup) (run : ActiveRun grid A p a n) :
    n ≤ A.length * (A.length - 1) := by
  apply Nat.le_trans _ (missingBound A p.E)
  induction run with
  | hit | miss => exact Nat.zero_le _
  | shift _ step _ ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (step.increase.drops nd))

theorem active_total (grid : Finset F) (nd : A.Nodup) (p : Net I F) :
    ∃ a n, ActiveRun grid A p a n := by
  classical
  suffices aux : ∀ k : ℕ, ∀ r : Net I F, missing A r.E ≤ k → ∃ a n, ActiveRun grid A r a n
      from aux _ p (Nat.le_refl _)
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro r le
    by_cases h : ∃ x, Hit grid A r x
    · obtain ⟨x,hx⟩ := h
      exact ⟨_,_,.hit hx⟩
    by_cases u : ∃ z, Up grid A r z
    · obtain ⟨z,hz⟩ := u
      obtain ⟨a,n,run⟩ := ih _ (lt_of_lt_of_le (hz.increase.drops nd) le)
        (r.move z) (Nat.le_refl _)
      exact ⟨_,_,.shift h hz run⟩
    exact ⟨_,_,.miss h u⟩

variable [Fintype I]

omit [DecidableEq I] in
theorem hit_iff (big : gridLimit I < grid.card) :
    (∃ x, Hit grid A p x) ↔ RankTwo.Interaction.Small A p.N := by
  constructor
  · rintro ⟨x,W,nd,sub,le,on,h⟩
    exact ⟨W,nd,sub,le,x,on.1,h⟩
  · rintro ⟨W,nd,sub,le,n⟩
    obtain ⟨x,on,h⟩ := (grid_scalar big).mp n
    exact ⟨x,W,nd,sub,le,on,h⟩

theorem up_of_exposure (big : gridLimit I < grid.card) {i j : I}
    (exp : Exposure p.E A W i j) (short : W.length ≤ 3) :
    ∃ z, Up grid A p z := by
  obtain ⟨z,on,g,edge⟩ := grid_guard big exp.found
  exact ⟨z,W,i,j,exp.nd,exp.inside,short,
    not_ne_iff.mp (fun h => exp.absent ((p.E_nil _ _).mpr h)),on,g,edge⟩

variable [Infinite F]

theorem active_correct {n : ℕ} (big : gridLimit I < grid.card) (nd : A.Nodup)
    (ha : p.Active) (run : ActiveRun grid A p a n) : p.Correct (support A) a := by
  induction run with
  | hit hit =>
    obtain ⟨_,_,sub,_,on,hx⟩ := hit
    exact ⟨on.1.mono sub,hx⟩
  | miss h u =>
    intro n
    rcases alternative nd ha n with small|⟨W,i,j,exp,short⟩
    · exact h ((hit_iff big).mpr small)
    · exact u (up_of_exposure big exp short)
  | @shift p a n z h step _ ih =>
    have rest := ih (step.active ha)
    obtain ⟨W,i,j,nod,sub,le,_,on,_,op,_⟩ := step
    have nw := (List.nodup_cons.mp (List.nodup_cons.mp nod).2).2
    have sw : W ⊆ A := fun _ h => sub (by simp [h])
    have zero : ¬ p.N (support W) :=
      fun nz => h ((hit_iff big).mpr ⟨W,nw,sw,by omega,nz⟩)
    exact rest.lift sw zero on.1 op

/-- Run on a subset after padding the unused terminal blocks.
Only the values on the subset are needed. -/
def baseSolver (grid : Finset F) : Solver I F := fun p T a =>
  ∃ (q : Net I F) (A : List I) (n : ℕ),
    q.Active ∧ A.Nodup ∧ support A = T ∧
    p.Padding q T ∧ ActiveRun grid A q a n

theorem baseSolves (big : gridLimit I < grid.card) :
    SolvesOn (baseSolver grid : Solver I F) (fun p S => p.Target true S) where
  total p T h := by
    obtain ⟨q,ha,eq⟩ := p.pad T h.1 (h.2 rfl)
    obtain ⟨A,nd,hs⟩ := finite_support T
    obtain ⟨a,n,r⟩ := active_total grid nd q
    exact ⟨a,q,A,n,ha,nd,hs,eq,r⟩
  sound p T _ a h := by
    obtain ⟨q,A,n,ha,nd,hs,eq,r⟩ := h
    have c := active_correct big nd ha r
    rw [hs] at c
    cases a with
    | none =>
      rintro ⟨x,on,hx⟩
      exact c ⟨x,on,(eq.eqtest x on).mp hx⟩
    | some x =>
      obtain ⟨on,hx⟩ := (show On T x ∧ q.ScalarTest x from c)
      exact ⟨on,(eq.eqtest x on).mpr hx⟩

end SymbolicRank.Net

