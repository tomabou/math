import PfaffianRecognition.Initialization
import PfaffianRecognition.Matching
import PfaffianRecognition.UniformProgram

/-!
# Finding Pfaffian Orientations in Polynomial Time

The programs take a list of edges on an explicitly given labelled vertex
set. They use only binary scalars. One returns an orientation, the other
returns a decision bit. The proof checks the input list and counts code
generation, initialization, scalar operations, indexing and control flow.
The polynomial also bounds code size and the bit lengths of all counters.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm

def success {X Y : Type} (p : Code Bit X (Option Y)) : Code Bit X Bool :=
  .optCase p (.bit false) (.bit true)

def construct (t : Plan) (n m : ℕ) := Cost.program t Bit n m
def recognize (t : Plan) (n m : ℕ) := success (construct t n m)

lemma success_work {X Y : Type} (p : Code Bit X (Option Y)) :
    (success p).work = p.work + 3 := rfl

lemma success_value {X Y : Type} (p : Code Bit X (Option Y)) (x : X) :
    (runField (success p) x).value = (runField p x).value.isSome := by
  letI := trivialHeight Bit
  unfold runField success
  rw [Code.run]
  simp only [Outcome.pay,Outcome.follow,Code.run,Outcome.tick]
  cases (p.run x).value <;> rfl

lemma success_indices {X Y : Type} (p : Code Bit X (Option Y)) (x : X) :
    letI := trivialHeight Bit
    (success p).indexPeak x = p.indexPeak x := by
  letI := trivialHeight Bit
  rw [success,Code.indexPeak]
  cases (p.run x).value <;> simp [Code.indexPeak]

def Executes {n m : ℕ} {Y : Type} (e : Startup) (T : Polynomial ℕ)
    (p : Code Bit (Graph n m) Y) : Prop :=
  letI := trivialHeight Bit
  p.leaves ≤ p.work ∧
  (e.run n m).steps + (e.run n m).peak + n + p.work ≤ T.eval (n+m) ∧
  ∀ G, (e.run n m).steps + (runField p G).steps ≤ T.eval (n+m) ∧
    p.indexPeak G ≤ T.eval (n+m)

variable {n m : ℕ} {t : Plan} {e : Startup} {T : Polynomial ℕ}

theorem construct_correct (cfg : t.Sound) (G : Graph n m) :
    Spec G (runField (construct t n m) G).value := Cost.program_correct cfg G

theorem recognize_correct (cfg : t.Sound) (G : Graph n m) :
    (runField (recognize t n m) G).value = true ↔ Yes G := by
  rw [recognize,success_value]
  exact (construct_correct cfg G).1

theorem time_bounds (budget : Budgeted t e T) (n m : ℕ) :
    Executes e (T + Polynomial.C 3) (construct t n m) ∧
    Executes e (T + Polynomial.C 3) (recognize t n m) := by
  letI := trivialHeight Bit
  have u := budget n m
  have v : (construct t n m).work ≤ Cost.programCost t n m := Cost.program_work t Bit n m
  have w : (recognize t n m).work = (construct t n m).work + 3 := success_work _
  have a (G : Graph n m) :
      (construct t n m).indexPeak G ≤ n + (construct t n m).work :=
    (Cost.program_indices t Bit G).trans (Nat.add_le_add_left (Code.steps_le_work _ G) _)
  have b (G : Graph n m) : (recognize t n m).indexPeak G ≤ n + (construct t n m).work :=
    (success_indices _ G).le.trans (a G)
  have eq : (T + Polynomial.C 3).eval (n+m) = T.eval (n+m)+3 := by simp
  constructor
  · refine ⟨Code.leaves_le_work _,by omega,fun G => ?_⟩
    have r : (runField (construct t n m) G).steps ≤ (construct t n m).work :=
      Code.steps_le_work _ _
    specialize a G
    constructor <;> omega
  · refine ⟨Code.leaves_le_work _,by omega,fun G => ?_⟩
    have r : (runField (recognize t n m) G).steps ≤ (recognize t n m).work :=
      Code.steps_le_work _ _
    specialize b G
    constructor <;> omega

/-- A single finite recipe generates every instruction, including numerical
operands and all layouts. Generation, startup and execution share one
polynomial bound. It also bounds counter bit lengths on every input. -/
def RunsIn {n m : ℕ} {Y : Type} (e : Startup) (r : Template.Recipe)
    (T : Polynomial ℕ) (p : Code Bit (Graph n m) Y) : Prop :=
  letI := trivialHeight Bit
  let u := r.run ⟨n,0,m,0⟩
  u.value = Template.erase p ∧ p.leaves ≤ p.work ∧
  u.steps + u.peak + (e.run n m).steps + (e.run n m).peak + n + p.work ≤ T.eval (n+m) ∧
  ∀ G, u.steps + (e.run n m).steps + (runField p G).steps ≤ T.eval (n+m) ∧
    p.indexPeak G ≤ T.eval (n+m)

theorem with_generation {Y : Type} {p : Code Bit (Graph n m) Y}
    {r : Template.Recipe} {Q U : Polynomial ℕ} (h : Executes e T p)
    (gen : ∀ d, (r.run d).steps + (r.run d).peak ≤ Q.eval d.size)
    (shape : (r.run ⟨n,0,m,0⟩).value = Template.erase p)
    (budget : T.eval (n+m) + Q.eval (n+m) ≤ U.eval (n+m)) :
    RunsIn e r U p := by
  letI := trivialHeight Bit
  have size := gen ⟨n,0,m,0⟩
  simp only [Dim.size,Nat.add_zero] at size
  obtain ⟨work,bound,cost⟩ := h
  refine ⟨shape,work,by omega,fun G => ?_⟩
  specialize cost G
  constructor <;> omega

theorem decision_recipe (t : Plan) :
    Template.Uniform fun i => Template.erase (recognize t i.r i.n) :=
  .pair (.tag .optCase) (.pair (Template.fixed_program t)
    (.pair (.tag (.bit false)) (.tag (.bit true))))

/-- Both finite recipes are chosen before n, m or any edges are given.
Yes uses mathlib's integer-valued permutation sign. Spec requires an
actual orientation on yes instances and no orientation on no instances. -/
theorem pfaffian_recognition_in_p :
    ∃ (t : Plan) (e : Startup) (dec build : Template.Recipe) (T : Polynomial ℕ),
      t.Sound ∧ Initializes t e ∧
      ∀ n m, RunsIn e dec T (recognize t n m) ∧ RunsIn e build T (construct t n m) ∧
        ∀ G : Graph n m,
          ((runField (recognize t n m) G).value = true ↔ Yes G) ∧
          Spec G (runField (construct t n m) G).value := by
  obtain ⟨t,cfg⟩ := plan_exists
  obtain ⟨e,T,init,time⟩ := initialization t
  obtain ⟨dec,A,hA⟩ := decision_recipe t
  obtain ⟨build,B,hB⟩ := Template.fixed_program t
  refine ⟨t,e,dec,build,T + Polynomial.C 3 + A + B,cfg,init,fun n m => ?_⟩
  obtain ⟨a,b⟩ := time_bounds time n m
  refine ⟨?_,?_,fun G => ⟨recognize_correct cfg G,construct_correct cfg G⟩⟩
  · apply with_generation (Q := A) b (fun d => (hA d).2) (hA ⟨n,0,m,0⟩).1
    simp only [Polynomial.eval_add]
    omega
  · apply with_generation (Q := B) a (fun d => (hB d).2) (hB ⟨n,0,m,0⟩).1
    simp only [Polynomial.eval_add]
    omega

end Pfaffian
