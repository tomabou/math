import FastLDMI.Arms.Dag.ExecReplay

/-! # The ordered two-column circuit

Compile once, evaluate on an arbitrary probe, and recover the support
of its first nonzero report. Each result and time come from one run.
-/
open Finset LDMI
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    {A : Finset I} {o : Order I} {n : ℕ} {C : Board I K}
    {T : List (I × I)} {S : List (Script I K)} {l : List (Label I K)}
    {w : Finset I} {v : Label I K} {ρ : I → K}

inductive Compile (o : Order I) (C : Board I K) (T : List (I × I)) :
    List (Label I K) → ℕ → Prop
  | issue {S n} : Prepare o C T S n →
      Compile o C T (Dag.issue T S).result (n+1+(Dag.issue T S).time)

inductive Recover (o : Order I) (C : Board I K) (v : Label I K) :
    Finset I → ℕ → Prop
  | start {w b n} : ExecReplay o (symbols C) v.2.stack ∅ 0 w b n →
      Recover o C v w (bill (K := K) o [.read,.read,.empty,.jump]+n)

structure Printed (C : Board I K) (T : List (I × I)) (l : List (Label I K)) : Prop where
  count : l.length < Fintype.card I
  effort : Work l ≤ 16 * volume I T
  stack : ∀ v ∈ l, v.2.stack.length ≤ 16 * volume I T
  silent : ∀ ρ, QuietList ρ l → ∀ u ∈ T, Refuted (symbols C) ρ univ u
  first : ∀ ρ v, Leading ρ v l → ∀ w b, Replay (symbols C) v.2.stack ∅ 0 w b →
    let M := view (symbols C) ρ
    FirstPair (symbols C) ρ univ T v.1 ∧
    Opt M univ (M v.1.1) (M v.1.2) w ∧ b ≤ w.card

omit [DecidableEq K] in
theorem Catalog.printed (c : Catalog C T S) : Printed C T (publish T S) := by
  obtain ⟨a,b,e⟩ := (c.correct 0).publish
  have u := c.size
  have g : nodes S ≤ 16 * volume I T := by unfold volume;omega
  exact ⟨a.trans_lt c.count,b.trans g,fun _ m => (e _ m).trans g,
    fun ρ => (c.correct ρ).exhaust,fun ρ _ h _ _ p => (c.correct ρ).leading h p⟩

theorem compile_terminates (b : Base (view (symbols C) 0) A univ)
    (o : Order I) (T : List (I × I)) : ∃ l n, Compile o C T l n := by
  obtain ⟨_,_,p⟩ := prepare_terminates b o T
  exact ⟨_,_,.issue p⟩

theorem Compile.sound (v : Compile o C T l n) (b : Base (view (symbols C) 0) A univ)
    (e : A.Nonempty) :
    Printed C T l ∧ n ≤ 7000000 * (Fintype.card I+1) * volume I T := by
  cases v with
  | @issue S n p =>
    obtain ⟨q,r⟩ := p.valid b e
    obtain ⟨x,y⟩ := issue_spec T S
    rw [x]
    refine ⟨q.printed,?_⟩
    have t := q.size
    unfold volume at *
    ring_nf at *
    omega

omit [DecidableEq K] in
theorem Printed.eval (p : Printed C T l) (ρ : I → K) :
    (evaluate ρ l).result = l.map (fun u => u.2.f.val ρ) ∧
    (evaluate ρ l).time ≤ 180 * volume I T := by
  obtain ⟨a,b⟩ := evaluate_spec ρ l
  refine ⟨a,?_⟩
  have h := p.effort
  unfold volume at *
  omega

theorem recover_terminates (b : Ordered (view (symbols C) 0))
    (o : Order I) (v : Label I K) : ∃ w n, Recover o C v w n := by
  obtain ⟨_,_,p⟩ := Replay.terminates b v.2.stack ∅ 0
  obtain ⟨_,r⟩ := p.run o
  exact ⟨_,_,.start r⟩

theorem Recover.sound (b : Ordered (view (symbols C) 0))
    (z : Printed C T l) (p : Leading ρ v l) (u : Recover o C v w n) :
    let M := view (symbols C) ρ
    FirstPair (symbols C) ρ univ T v.1 ∧
    Opt M univ (M v.1.1) (M v.1.2) w ∧
    n ≤ 6000000 * (Fintype.card I+1) * volume I T := by
  cases u with
  | @start q m k =>
    obtain ⟨r,s⟩ := k.spec b
    obtain ⟨a,y,h⟩ := z.first _ _ p _ _ r
    refine ⟨a,y,?_⟩
    have n := z.stack v p.mem
    have g := h.trans (card_le_univ _)
    rw [mul_zero,add_zero] at s
    refine (Nat.add_le_add (local_le _ _ (by simp)) s).trans ?_
    have d : 2*v.2.stack.length+1+q ≤ 34*volume I T := by unfold volume at *;omega
    refine (Nat.add_le_add_left (Nat.mul_le_mul_left _ d) _).trans ?_
    simp only [fee,rate,Axis.length_eq,volume]
    ring_nf;omega

end FastLDMI.Arms.Dag
