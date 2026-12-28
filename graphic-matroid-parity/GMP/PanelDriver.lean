import GMP.Program
import GMP.Certificates
import GMP.Panels.Cumulative

/-!
# Interface between the executable panel sweep and the odd-length driver

A plan contains the numerical rectangles, a realization/closure policy,
a query order and a real decoder. Its output is computed by `Panels.sweep`,
including the actual cap test. The proof needs an interpretation of the
committed records in the original fundamental matrix and a representation
of every larger tight exchange after a restart. It does not take a
restart inequality, a comparison result or optimality as hypotheses.
-/

namespace GMP.PanelDriver

open UMP UMP.Augment
open GMP.Panels.Program
open GMP.Certificate

variable {F : Type} [Field F] {n m k K cap : ℕ} {A : PairMatrix F n m}
variable {s : Selection m}

/-- An executable plan at one length for one initial real selection. -/
structure Plan (n m : ℕ) where
  width : ℕ
  levels : List ℕ
  initial : Matrices width levels
  queries : List (Fin width × Fin width)
  policy : Panels.Policy (Fin width) (Memory width levels) (Witness levels)
    (Matrices width levels)
  decode : List (Pick width levels) → Selection m × Finset (Fin n)

namespace Plan

variable (q : Plan n m)

def batch (cap : ℕ) :=
  Panels.sweep (device q.width q.levels) q.policy q.queries cap
    ((device q.width q.levels).initial q.initial)

def outcome (cap : ℕ) : Driver.Outcome m :=
  let b := q.batch cap
  ⟨(q.decode b.chosen).1, b.chosen.length, decide (b.chosen.length = cap)⟩

/-- One regular extension from an actually queried central pair. -/
def Available (b : Matrices q.width q.levels) : Prop :=
  ∃ i j, (i,j) ∈ q.queries ∧ ∃ path, Regular q.width q.levels b i j path

/-- The only graph-specific facts required about a committed sequence. -/
def Interprets {Z : Finset (Fin n)} (hZ : Completed A s Z) (k K cap : ℕ)
    (ps : List (Pick q.width q.levels)) (b : Matrices q.width q.levels) : Prop :=
  ∃ h : Exchange hZ (q.decode ps).1 (q.decode ps).2 ps.length (Driver.dist k),
    ps.length < cap → ∃ d : Chart F (Driver.dist k) ps.length K, Embeds h d (q.Available b)

/-- The model and policy concern local operations. Interpretation concerns
real graph exchanges represented by the resulting sequence. -/
def Verified (A : PairMatrix F n m) (s : Selection m) (k K cap : ℕ) : Prop :=
  ∃ (L X : Type) (_ : Field L)
      (v : Matrices q.width q.levels → Fin q.width → X → L)
      (ok : Matrices q.width q.levels → Memory q.width q.levels → Prop),
    Panels.Model (device q.width q.levels) v ok (Regular q.width q.levels) ∧
    Panels.Legit (device q.width q.levels) v ok (Regular q.width q.levels) q.policy ∧
    ∃ (Z : Finset (Fin n)) (hZ : Completed A s Z),
      ∀ ps b, Panels.Replay (device q.width q.levels) q.policy ok
        (Regular q.width q.levels) q.initial ps b →
        ps.length ≤ cap → q.Interprets hZ k K cap ps b

/-- For the plain policy, interpretation can instead be checked by the
cumulative minors of the starting rectangles. -/
theorem verified_plain {Z : Finset (Fin n)} (hZ : Completed A s Z)
    (hp : q.policy = Panels.plain)
    (geo : ∀ ps b, Run q.width q.levels q.initial ps b →
      Cumulative q.width q.levels q.initial ps → ps.length ≤ cap →
      q.Interprets hZ k K cap ps b) : q.Verified A s k K cap := by
  obtain ⟨L, X, inst, _, v, ok, hm⟩ := model q.width q.levels
  refine ⟨L, X, inst, v, ok, hm, ?_, Z, hZ, ?_⟩
  · rw [hp]
    exact Panels.plain_legit _ _ _ _
  · intro ps b hr hle
    rw [hp] at hr
    have h := replay_run hr
    exact geo ps b h h.cumulative hle

variable {q}

/-- The comparison count is derived from the actual table computation.
It is separate from the word-RAM cost of the comparison primitives. -/
theorem Verified.law (h : q.Verified A s k K cap) (hs : Lower A s (Driver.dist k)) :
    Driver.TableLaw A K cap k s (q.outcome cap) ∧
    (q.batch cap).attempts ≤
      4 * (q.width + q.levels.sum) + (q.outcome cap).entry.wins * q.levels.length := by
  obtain ⟨L, X, inst, v, ok, hm, hp, Z, hZ, geo⟩ := h
  obtain ⟨hr, hle, hb, hmiss⟩ := hm.batch hp q.queries cap q.initial
  obtain ⟨hx, embed⟩ := geo _ _ hr hle
  refine ⟨?_, ?_⟩
  · apply Certificate.tableLaw (available := q.Available (q.batch cap).final.1) hs hx hle
    · exact decide_eq_true_iff
    · rintro hlt ⟨i, j, hq, path, hreg⟩
      exact hmiss hlt i j hq ⟨path, hreg⟩
    · exact embed
  · rw [depth] at hb
    apply hb.trans
    apply Nat.add_le_add_right
    have := capacity q.width q.levels
    omega

end Plan

/-- The caller supplies the frozen table construction. A shortest-gain
routine supplies both the fresh Boolean check and the terminal phase. -/
def engine (make : ℕ → Selection m → Plan n m) (next : Driver.Serial.Next m) :
    Driver.Engine m where
  table := fun k s => (make k s).outcome (Policy.cap n k)
  probe := Driver.Serial.probe next
  next := next

theorem contract {make : ℕ → Selection m → Plan n m} {next : Driver.Serial.Next m}
    (hn : Driver.Serial.Exact A next)
    (h : ∀ k s, Lower A s (Driver.dist k) →
      (make k s).Verified A s k (Policy.K n k) (Policy.cap n k)) :
    Driver.Contract A (Policy.K n) (Policy.cap n) (engine make next) :=
  ⟨Policy.cap_pos n, fun k s hs => ((h k s hs).law hs).1,
    fun _ _ hs => Driver.Serial.probe_spec hn hs, hn⟩

variable {G : Instance (Fin n) (Fin m)}

/-- Complete the pipeline with an independently chosen greedy test. -/
def compile (G : Instance (Fin n) (Fin m))
    (test : Selection G.retained.card → Bool)
    (make : ℕ → Selection G.retained.card → Plan G.active.card G.retained.card)
    (next : Driver.Serial.Next G.retained.card) : GMP.Program G :=
  ⟨test, engine make next⟩

theorem valid {test : Selection G.retained.card → Bool}
    {make : ℕ → Selection G.retained.card → Plan G.active.card G.retained.card}
    {next : Driver.Serial.Next G.retained.card}
    (ht : ∀ s, test s = true ↔ Independent G.pack.reduced.matrix s)
    (hn : Driver.Serial.Exact G.pack.reduced.matrix next)
    (h : ∀ k s, Lower G.pack.reduced.matrix s (Driver.dist k) →
      (make k s).Verified G.pack.reduced.matrix s k
        (Policy.K G.active.card k) (Policy.cap G.active.card k)) :
    (compile G test make next).Valid :=
  ⟨fun _ => ht, fun _ => contract hn h⟩

end GMP.PanelDriver
