import FastLDMI.Blocking.Pipe.Tier.LiteAscend
import FastLDMI.Execution.Steps.Events

/-!
# Tabulating the cells of a speculative page

A mask is represented by a table at the page addresses and one cached
minimum. Off the page the old contents may be arbitrary. The hypotheses
below refer only to the installed inventory and the supplied handles.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
open Finset LDMI Micro Arms.Dag Control FastLDMI.Steps
noncomputable section
variable {I A : Type} [LinearOrder I] {H U V : Finset I} {l : List I}
  {u v : I → Bool} {a b : Tag I} {k : I}


def Supplied (H : Finset I) (l : List I) := (∀ i, i ∈ l ↔ i ∈ H) ∧ l.length = H.card

theorem supplied [Fintype I] (o : Order I) (H : Finset I) : Supplied H (entries o H) :=
  ⟨fun _ => entries_mem,entries_length ..⟩

def Shows (H : Finset I) (u : I → Bool) (U : Finset I) :=
  ∀ i ∈ H, u i = true ↔ i ∈ U

structure Mask (I : Type) where
  bits : I → Bool
  low : Option I

def Matches (H : Finset I) (x : Mask I) (a : Tag I) :=
  Shows H x.bits a.bits ∧ x.low = a.low

variable (f : I → Evaluation A) (old : I → A)

/-- The result array and input are distinct. This accumulator may have
arbitrary initial contents. The caller pays for allocation and return. -/
def sweep : List I → Evaluation (I → A)
  | [] => ⟨old,[.branch]⟩
  | j::t =>
    let r := sweep t
    let p := f j
    ⟨Function.update r.value j p.value,
      [.branch,.load,.load] ++ r.events ++ p.events ++ [.store,.jump]⟩

theorem sweep_cell (i : I) (h : i ∈ l) : (sweep f old l).value i = (f i).value := by
  induction l with
  | nil => cases h
  | cons j l ih =>
    simp only [sweep]
    by_cases p : i = j
    · subst i
      rw [Function.update_self]
    rw [Function.update_of_ne p]
    exact ih ((List.mem_cons.mp h).resolve_left p)

theorem sweep_off (i : I) (h : i ∉ l) : (sweep f old l).value i = old i := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at h
    simp only [sweep,Function.update_of_ne h.1,ih h.2]

theorem sweep_le {n : ℕ} (b : ∀ i, (f i).events.length ≤ n) (l : List I) :
    (sweep f old l).events.length ≤ 1+l.length*(5+n) := by
  induction l with
  | nil => simp [sweep]
  | cons j l ih =>
    have := b j
    simp only [sweep,List.length_append,List.length_cons,List.length_nil,Nat.add_mul,
      Nat.one_mul]
    omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Lanes
