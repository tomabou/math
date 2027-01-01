import FastLDMI.Scan.Code.Result

/-!
# Deterministic static search in quadratic scalar cost

The proof uses a rational-function model for soundness. Neither
polynomial arithmetic nor a choice of field elements enters the code.
All tests on the computed partition can subsequently be answered in
linear time per test, including on the internal hyperplanes.
-/
open LDMI
open scoped Classical Matrix
namespace FastLDMI.Scan
open Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]

def Compute (d : Axis V) (D : Data V K) (s : State V K) (f : V → K) (t : ℕ) : Prop :=
  (Machine.Code.partition d K).run D (s,f) t

def Query (d : Axis V) (s : State V K) (r : V → K) (b : Bool) (t : ℕ) : Prop :=
  (Machine.Code.check d K).run (s,r) b t

theorem unique_compute (d : Axis V) {D : Data V K} {s s' : State V K} {f f' : V → K}
    {t t' : ℕ} (x : Compute d D s f t) (y : Compute d D s' f' t') :
    s = s' ∧ f = f' ∧ t = t' := by
  have e := x.1.trans y.1.symm
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e,x.2.trans y.2.symm⟩

theorem unique_query (d : Axis V) {s : State V K} {r : V → K} {b b' : Bool}
    {t t' : ℕ} (x : Query d s r b t) (y : Query d s r b' t') :
    b = b' ∧ t = t' := ⟨x.1.trans y.1.symm,x.2.trans y.2.symm⟩

theorem query_exact (d : Axis V) (s : State V K) (r : V → K) :
    ∃ b t, Query d s r b t ∧ t ≤ 256*(Fintype.card V+1) ∧
      (b = true ↔ s.detects r) := by
  refine ⟨_,_,⟨rfl,rfl⟩,?_,decide_eq_true_iff⟩
  rw [← d.length_eq]; exact (Machine.Code.check d K).bounded _

/-- The computed state is sufficient for all input-field probes, even
those supplied after the scan has terminated. -/
theorem deterministic_static (d : Axis V) {D : Data V K} (a : Proper D) :
    ∃ (s : State V K) (f : V → K) (t : ℕ) (p : Frame D.hub),
      Compute d D s f t ∧ t ≤ 42000*(Fintype.card V+1)^2 ∧
      s.Closed a.model ∧ f = s.label D ∧ p.tag = s.tag ∧ p.kind = s.kind ∧
      p.In f D.c ∧
      (∀ v, p.Out f v → p.In f ((D.B - p.inside D.B) *ᵥ v)) ∧
      (∀ r, ∃ b t', Query d s r b t' ∧ t' ≤ 256*(Fintype.card V+1) ∧
        (b = true ↔ Pass D.hub D.B D.c r)) ∧
      (∀ i, p.mode i = .full → f (s.tag i) = 1 ∧
        ∀ r, Pass D.hub (p.inside D.B) (p.cut i f) r ↔
          Pass D.hub D.B D.c (p.cut i r)) := by
  let s := output d D
  have h : s.Closed a.model := complete a.facts d
  refine ⟨s,s.label D,_,h.valid.frame,⟨rfl,rfl⟩,?_,h,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · rw [← d.length_eq]; exact (Machine.Code.partition d K).bounded _
  · exact h.source (RingHom.id K)
  · exact h.cross (RingHom.id K)
  · intro r
    obtain ⟨b,t,q,c,e⟩ := query_exact d s r
    exact ⟨b,t,q,c,e.trans (h.detects_iff a r)⟩
  · exact fun i g => ⟨h.valid.label_one g,h.internal_iff a g⟩

end
end FastLDMI.Scan
