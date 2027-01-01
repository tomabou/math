import FastLDMI.Scan.Loop
import LDMI.Scale

/-!
# Deterministic scans in the order of a finite axis

The source is processed before the array of confirmed directions.
The position of equal minima in the scan does not affect correctness.
-/
open LDMI
open scoped Classical
namespace FastLDMI.Scan.State
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {s : State V K} {i : V} {a : Option V}

def choose (d : Axis V) (P : V → Prop) : Option V :=
  d.indices.foldl (fun y i => if P i then some i else y) none

omit [Fintype V] [DecidableEq V] in
theorem chosen (d : Axis V) (P : V → Prop) :
    (match choose d P with
     | none => ∀ j, ¬P j
     | some i => P i) := by
  have aux (l : List V) :
      match l.foldl (fun y i => if P i then some i else y) (none : Option V) with
      | none => ∀ j ∈ l, ¬P j
      | some i => P i := by
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l x ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
      by_cases q : P x
      · rw [if_pos q]; exact q
      · rw [if_neg q]; split at * <;> grind
  have g := aux d.indices
  unfold choose
  split at * <;> first | assumption | exact fun j => g j (d.contains j)

def consider (s : State V K) (D : Data V K) (i : V) (b : Option (Option V))
    (a : Option V) : Option (Option V) :=
  if s.clash D i a then
    match b with
    | none => some a
    | some z => if s.rank a < s.rank z then some a else some z
  else b

def Best (s : State V K) (D : Data V K) (i : V) (l : List (Option V)) :
    Option (Option V) → Prop
  | none => ∀ a ∈ l, ¬s.clash D i a
  | some b => s.clash D i b ∧ ∀ a ∈ l, s.clash D i a → s.rank b ≤ s.rank a

theorem Best.snoc {l : List (Option V)} {b : Option (Option V)} (g : s.Best D i l b)
    (a : Option V) : s.Best D i (l ++ [a]) (s.consider D i b a) := by
  rcases b with _|x <;> simp only [Best,consider,List.mem_append,List.mem_singleton] at *
  all_goals split_ifs <;> grind

def collision (s : State V K) (D : Data V K) (i : V) (d : Axis V) :=
  d.indices.foldl (fun y j => s.consider D i y (some j)) (s.consider D i none none)

theorem earliest_found (s : State V K) (D : Data V K) (i : V) (d : Axis V) :
    (match s.collision D i d with
     | none => ∀ a, ¬s.clash D i a
     | some a => s.earliest D i a) := by
  have aux (l : List V) :
      s.Best D i (none :: l.map some)
        (l.foldl (fun y j => s.consider D i y (some j)) (s.consider D i none none)) := by
    induction l using List.reverseRecOn with
    | nil =>
      have g : s.Best D i [] none := by simp [Best]
      exact g.snoc none
    | append_singleton l j ih =>
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,List.map_append,
        List.map_cons,List.map_nil]
      exact ih.snoc _
  have g : s.Best D i (none :: d.indices.map some) (s.collision D i d) := aux _
  have cover (a : Option V) : a ∈ none :: d.indices.map some := by
    cases a <;> simp [d.contains]
  cases e : s.collision D i d with
  | none => rw [e,Best] at g; exact fun a => g a (cover a)
  | some a => rw [e,Best] at g; exact ⟨g.1,fun b => g.2 b (cover b)⟩

end
end FastLDMI.Scan.State
