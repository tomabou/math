import NR15.Tier.StudyFull
/-! Endpoint-specific formulation independent of the physical
scalar order chosen by the flat solver. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Witness.Endpoint
open NR53 NR53.Phys NR53.Skew NR53.Front Finset Classical Matrix
open NR53.Branched NR15.Digit NR53.Phase NR53.Wedge NR53.Wedge.Recover
open NR15.Root.Tags NR15.Flag.Ordered NR15.Root.DNS.Spine
open NR15.Root.Flag (Sequence LexNormal)
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F}
  {b : Witness t x} {a : Mem F} {e : b.Endpoint a}

abbrev Family (e : b.Endpoint a) := e.d.H → Flag.Ordered.Ledger F b.n (Fin t.pairs)
variable {d : Family e}
  (v : Crown.Valid d e.d.R (arrival t x a) e.Q)
  (r : e.Registered)

include v r

theorem stars :
    Stars (Crown.table d e.d.R (arrival t x a)) (Crown.owner d) :=
  Top.stars v r e.d.stack e.vacuum

theorem published {w : Sequence (Crown.Cells d) F} (y : e.Feedback)
    (lex : LexNormal (Crown.table d e.d.R (arrival t x a)) (Crown.owner d)
      univ (Crown.trial d e.d.R (arrival t x a)) (Crown.rank d) w)
    (free : LinearIndependent F (TF.emitted w)) :
    Published (due t x) y.shown (Crown.label d) w id := by
  have k : Known e.Q Set.univ (Top.form e.d.D (arrival t x a))
      (Top.row e.d.D (arrival t x a)) y.shown := by
    intro J
    obtain ⟨u,l⟩ := y.use J
    exact ⟨_,_,_,_,l,rfl⟩
  exact Top.all_rows v r e.safe k (stars v r) lex free y.visible

omit v r in
theorem short {key : Selection t.pairs → ℤ} {J : Selection t.pairs}
    (y : e.Feedback) (h : ∀ K L, key K < key L → charge t x K ≤ charge t x L)
    (m : J ∈ greedy F y.shown key) : J.card ≤ 2*t.rows+2 := by
  have l := greedy_nonzero (y.subset h m)
  apply many b.old.basis.2 b.same (y.line J)
  intro u
  apply l
  funext i
  obtain ⟨j,rfl⟩ := b.legs.surjective i
  exact congrFun u (some j)

end NR15.Tier.Study.Witness.Endpoint
