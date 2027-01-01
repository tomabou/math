import FastLDMI.Execution.Steps.Ledger

/-! Updating a subset of the first-contact ledger without making a copy. -/

open LDMI
namespace FastLDMI.Steps.ActiveRow
open Scan Scan.State Spoke

variable {V K : Type} [DecidableEq V] [Fintype V] [Field K] [DecidableEq K]
    {D : Data V K} {M : Model D} {s : State V K} {i j : V} {a : Ledger V}
    {l r : List V} {d : Axis V}

theorem each_exact (d : Axis V) (D : Data V K)
    (h : s.seen (s.tag i)) (p : a.2 (s.tag i) = s.first (s.tag i))
    (n : l.Nodup)
    (k : ∀ j ∈ l, a.1 j = s.seen j ∧ a.2 j = s.first j) :
    Tick.each (applyHere d D (skeleton s) i) a l = Tick.each (mark d D s i) a l := by
  induction l generalizing a with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨nz,n⟩ := List.nodup_cons.mp n
    obtain ⟨hz,hf⟩ := k j (.head _)
    have same : (mark d D s i a j).val.2 (s.tag i) = s.first (s.tag i) := by
      rw [marked]
      by_cases e : s.tag i = j
      · subst j
        simp [State.commit,h]
      simp [e,p]
    have tail : ∀ q ∈ l, (mark d D s i a j).val.1 q = s.seen q ∧
        (mark d D s i a j).val.2 q = s.first q := by
      intro q u
      have e : q ≠ j := by rintro rfl; exact nz u
      simpa only [marked,Function.update_of_ne e] using k q (.tail _ u)
    have u := ih same n tail
    rw [Tick.each,Tick.each,one d D p hz hf,u]

/-- Only the scalar fields and handles other than the changing pair are
needed in the fixed part of the loop body. -/
def sweep (d : Axis V) (D : Data V K) (s : State V K) (i : V) (l : List V) :=
  Tick.each (applyHere d D (skeleton s) i) (s.seen,s.first) l

theorem sweep_exact (d : Axis V) (w : s.Valid M) (q : s.waits D i) (n : l.Nodup) :
    sweep d D s i l = putAll d D s i l :=
  each_exact d D (w.awake q.active) rfl n (fun _ _ => ⟨rfl,rfl⟩)

omit [DecidableEq V] [Fintype V] [Field K] [DecidableEq K] in
/-- The dummy fields used when describing the header can be discarded.
No initialization or scan of those fields is necessary. -/
theorem any_header (s : State V K) (u a : Ledger V) :
    readAt (readAt s u) a = readAt (skeleton s) a := rfl

end FastLDMI.Steps.ActiveRow
