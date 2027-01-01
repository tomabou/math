import FastLDMI.Hunt.View
import FastLDMI.Scan.Select

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Hunt
open Scan Star
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  {D : Data V K} {M : Model D} {s t : State V K} {i j k h : V} {a : Option V}
  {q : V → ℤ} {c : ℤ} {C : Finset V}

def Covers (D : Data V K) (C : Finset V) (i : V) (l : List V) :=
  ∀ j ∈ C, D.hub j ≠ D.hub i → j ∈ l

/-- Commit the confirmed column. Touch the ledger only on the scanned list. -/
def save (D : Data V K) (t : State V K) (i : V) (l : List V) : State V K :=
  let u := t.commit D i
  { u with seen := fun j => if j ∈ l then u.seen j else t.seen j
           first := fun j => if j ∈ l then u.first j else t.first j }

def lookup (D : Data V K) (t : State V K) (i : V) (l : List V) :=
  l.foldl (fun y j => t.consider D i y (some j)) (t.consider D i none none)

variable {l : List V}
theorem lookup_best (t : State V K) (D : Data V K) (i : V) (l : List V) :
    t.Best D i (none :: l.map some) (lookup D t i l) := by
  unfold lookup
  induction l using List.reverseRecOn with
  | nil =>
    have g : t.Best D i [] none := by simp [State.Best]
    exact g.snoc none
  | append_singleton l j ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
      List.map_cons,List.map_nil]
    exact ih.snoc _

namespace View
variable (v : s.Valid M) (w : View s t) (g : Covers D C i l)
include v w g

theorem found (u : Local s C) :
    match lookup D t i l with
    | none => ∀ a, ¬s.clash D i a
    | some a => s.earliest D i a := by
  have z := lookup_best t D i l
  have cov (a) (p : s.clash D i a) : a ∈ none :: l.map some := by
    cases a with
    | none => exact List.mem_cons_self
    | some j =>
      have n : s.tag j ≠ s.tag i := p.2.1
      have m := g j (u.read v p.1) (fun e => n (v.star_tag e))
      simp [m]
  split
  · rename_i e; rw [e,State.Best,← w.clash v] at z
    exact fun a p => z a (cov a p) p
  · rename_i e; rw [e,State.Best,← w.clash v,← w.rank] at z
    exact ⟨z.1,fun a p => z.2 a (cov a p) p⟩

theorem save (r : Range D C) (x : s.waits D i) :
    View (s.commit D i) (Hunt.save D t i l) := by
  have kept (j) (p : Needed s j) (no : j ∉ l) :
      s.seen j = true ∨ (D.B *ᵥ s.trial D i) j = 0 := by
    by_cases m : j ∈ C
    · have z : s.tag j = s.tag i := v.star_tag (by by_contra h; exact no (g j m h))
      have a : s.active j := fun e => x.active ((State.has_tag z.symm).1.trans e)
      have f := p.resolve_left a
      exact .inl (f ▸ v.awake a)
    · exact .inr (by simp [mulVec,dotProduct,r.row j m])
  refine ⟨w.tag,w.kind,?_,?_,?_,?_,?_,congrArg (·+1) w.last⟩
  · simp only [Hunt.save,State.commit,w.stamp,w.last]
  · simp only [Hunt.save,State.commit,w.side,w.tag]
  · simp only [Hunt.save,State.commit,w.coeff,w.ratio v]
  · intro j p; change Needed s j at p
    by_cases m : j ∈ l
    · simp only [Hunt.save,State.commit,if_pos m,w.seen j p,w.trial v]
    · simp only [Hunt.save,State.commit,if_neg m,← w.seen j p]
      rcases kept j p m with z|z <;> simp [z]
  · intro j p; change Needed s j at p
    by_cases m : j ∈ l
    · simp only [Hunt.save,State.commit,if_pos m,w.seen j p,w.first j p,w.trial v]
    · simp only [Hunt.save,State.commit,if_neg m,← w.first j p]
      rcases kept j p m with z|z <;> simp [z]
end View


end
end FastLDMI.Hunt
