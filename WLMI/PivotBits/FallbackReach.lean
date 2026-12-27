import WLMI.PivotBits.FallbackStates

/-!
# Both outer loops of the deterministic solver

These invariants concern the programs used by the solver and the certificate
generator.  The inner states are closed under arbitrary plan choices, including
early exits, and hence cover the plans actually found by either search.
-/
noncomputable section
namespace WLMI.PivotBits.Solver
open WLMI.Model WLMI.Height
variable {K : Type} [Field K] [DecidableEq K] {r n b : ℕ} {g : Gauge K}
    {D F : Tab K r n} {S : Pair K r n} {p : Input K r n}

omit [DecidableEq K] in
theorem origin (D F : Tab K r n) (w : Wt n) : From D F (start D F w).1 :=
  ⟨.start,.start⟩

theorem From.aug {x y : State K r n} {w : Wt n}
    (h : From D F x.1) (he : augment w x = some y) : From D F y.1 := by
  unfold augment at he
  split at he
  · contradiction
  · obtain ⟨S,hs,rfl⟩ := Option.map_eq_some_iff.mp he
    exact h.arrive hs

omit [DecidableEq K] in
theorem From.moved (h : From D F S) (pl : Plan r n) :
    From D F (Cert.moveTo S pl).1 := by
  unfold Cert.moveTo
  cases he : loop (WLMI.move pl.2.1) (r+1) (S,pl.1) with
  | none => exact h
  | some V => exact h.arrive he

theorem From.round {x y : Collect K r n} {w : Wt n}
    (h : From D F x.1.1) (he : roundStep w x = .inl y) : From D F y.1.1 := by
  unfold roundStep at he
  split at he
  · contradiction
  · rename_i z hz
    cases he
    exact h.aug hz

def Record (D F : Tab K r n) (z : Cert.Trace K r n) :=
  From D F z.1.1 ∧ From D F z.2.1.1

omit [DecidableEq K] in
theorem Record.init (D F : Tab K r n) (w : Wt n) :
    Record D F (Cert.init D F w) := ⟨origin D F w,origin D F w⟩

omit [DecidableEq K] in
theorem From.save {s : Cert.Saved K r n} {y : State K r n}
    (h : From D F s.1.1) (hy : From D F y.1) (w : Wt n) :
    From D F (Cert.save w s y).1.1 := by
  unfold Cert.save
  split
  · split
    · exact hy
    · exact h
  · exact h

theorem Record.step {z : Cert.Trace K r n} (hz : Record D F z) (w : Wt n) :
    Record D F (Sum.elim id Prod.fst (Cert.step w z)) := by
  unfold Cert.step Cert.next
  cases Cert.find z.1.1 w z.1.2 with
  | inl q => exact hz
  | inr pl =>
    have hy := hz.1.moved pl
    exact ⟨hy,hz.2.save hy w⟩

theorem Record.keep {z v : Cert.Trace K r n} {w : Wt n}
    (h : Record D F z) (hv : Reached (Cert.step w) z v) : Record D F v := by
  apply hv.invariant h
  intro a b ha he
  have hs := ha.step w
  rw [he] at hs
  exact hs

theorem generate (p : Input K r n) : Record p.1 p.2.1 (result Cert.generateCode p).1 := by
  rw [result_eq]
  dsimp only [Cert.generate]
  have hz := Record.init p.1 p.2.1 p.2.2
  cases he : loop (Cert.step p.2.2) (r+1) (Cert.init p.1 p.2.1 p.2.2) with
  | none => exact hz
  | some y =>
    obtain ⟨u,hu,he⟩ := finish he
    have hs := (hz.keep hu).step p.2.2
    rw [he] at hs
    exact hs

/-- Entry points for all three nested loop bodies, using the actual typed commands. -/
def rounds (p : Input K r n) :=
  Reached (fun z : Collect K r n => result Build.roundCode (p.2.2,z))
    (result Build.startCode p,vacant r n)

def certificates (p : Input K r n) :=
  Reached (fun z : Cert.Trace K r n => result Cert.stepCode (p.2.2,z))
    (Cert.init p.1 p.2.1 p.2.2)

def walking (S : Pair K r n) (pl : Plan r n) :=
  Reached (fun z : Pair K r n × Fin r => result Build.moveCode (pl.2.1,z)) (S,pl.1)

theorem solve_prefix {x : Collect K r n} (h : rounds p x) : From p.1 p.2.1 x.1.1 := by
  simp only [rounds,result_eq] at h
  exact h.invariant (P:=fun z => From p.1 p.2.1 z.1.1) (origin _ _ _)
    (fun _ _ ha he => ha.round he)

theorem cert_prefix {x : Cert.Trace K r n} (h : certificates p x) : Record p.1 p.2.1 x := by
  simp only [certificates,result_eq] at h
  exact (Record.init _ _ _).keep h

/-- Both old and new pairs in the outer and inner loops of either program.
Any plan is permitted in an inner walk, including one with no exit. -/
inductive Visited (p : Input K r n) : Pair K r n → Prop
  | round {x} (h : rounds p x) : Visited p x.1.1
  | current {x} (h : certificates p x) : Visited p x.1.1
  | saved {x} (h : certificates p x) : Visited p x.2.1.1
  | output : Visited p (result Cert.generateCode p).1.1.1
  | best : Visited p (result Cert.generateCode p).1.2.1.1
  | inner {S : Pair K r n} {pl y} (h : Visited p S) (hy : walking S pl y) : Visited p y.1
  | moved {S : Pair K r n} (h : Visited p S) (pr : Prev r n) (j : Fin r) :
      Visited p (Sum.elim Prod.fst id (result Build.moveCode (pr,S,j)))
  | walked {x y : State K r n} (h : Visited p x.1) (pl : Plan r n)
      (he : result Build.walkCode ((p.2.2,x),pl) = some y) : Visited p y.1
  | augmented {x y : State K r n} (h : Visited p x.1)
      (he : result Build.augCode (p.2.2,x) = some y) : Visited p y.1
  | movedTo {x : State K r n} (h : Visited p x.1) (pl : Plan r n) :
      Visited p (result Cert.moveToCode ((p.2.2,x),pl)).1

theorem Visited.trace (h : Visited p S) : From p.1 p.2.1 S := by
  induction h with
  | round h => exact solve_prefix h
  | current h => exact (cert_prefix h).1
  | saved h => exact (cert_prefix h).2
  | output => exact (generate p).1
  | best => exact (generate p).2
  | inner _ hy ih =>
    simp only [walking,result_eq] at hy
    exact ih.walk hy
  | moved _ pr j ih => exact move_run ih pr j
  | walked _ _ he ih =>
    rw [result_eq] at he
    obtain ⟨S,hs,rfl⟩ := Option.map_eq_some_iff.mp he
    exact ih.arrive hs
  | augmented _ he ih =>
    rw [result_eq] at he
    exact ih.aug he
  | movedTo _ pl ih =>
    rw [result_eq]
    exact ih.moved pl

theorem Visited.height (h : Visited p S) (hd : Table g (Matrix.of p.1) b)
    (hf : Table g (Matrix.of p.2.1) b) : Tables g S (budget g r b) :=
  h.trace.height hd hf

theorem deterministic_all (p : Input K r n) (hd : Table g (Matrix.of p.1) b)
    (hf : Table g (Matrix.of p.2.1) b) :
    (∃ out t, (deterministic K r n).run p = (out,t) ∧ Correct p out ∧
      t ≤ 6000*(n+1)*(r+1)^3) ∧
    ∀ S, Visited p S → Tables g S (budget g r b) ∧
      ∀ i e, Joint g (Terms S.1.1 i e) (pivotBudget g (budget g r b)) ∧
             Joint g (Terms S.2.1 i e) (pivotBudget g (budget g r b)) := by
  refine ⟨deterministic_correct p,?_⟩
  intro S hs
  have ht := hs.height hd hf
  exact ⟨ht,fun i e => ⟨terms ht.1 i e,terms ht.2 i e⟩⟩

end WLMI.PivotBits.Solver
