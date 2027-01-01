import FastLDMI.Arms.Finish.Search
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Correctness, termination and counted refreshes for greedy search -/

variable {P Q : Pack V K}


theorem search_ok (h : MM.Realizes g ε S T C D) (d : Axis V) (G : ℕ)
    (i : Ready P l.toFinset b) (z : l.Nodup) (a : l.length ≤ d.len) (v : l.length ≤ r) :
    Done P l G C D ε d.len b (search g d b r G l P) := by
  have t := Nat.zero_lt_of_lt i.short
  induction r generalizing P G l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst l
    rw [search]
    exact stop_ok d t (by simp only [List.toFinset_nil];exact Selected.empty _ _)
  | succ r ih =>
    cases G with
    | zero =>
      rw [search]
      exact stop_ok d t (Selected.zero _ _)
    | succ G =>
      cases l with
      | nil =>
        rw [search]
        exact stop_ok d t (by simp only [List.toFinset_nil];exact Selected.empty _ _)
      | cons x l =>
        obtain ⟨x₀,u⟩ := List.nodup_cons.mp z
        have x₁ : x ∉ l.toFinset := by simpa using x₀
        rw [List.toFinset_cons] at i
        rw [List.length_cons] at a v
        have n : l.length ≤ d.len := by omega
        have w := toll_le x i.short n
        have s := (probe_ok P x l).1
        simp only [search]
        cases c : (probe P x l).value with
        | none =>
          rw [c] at s
          have i₁ := i.restrict (subset_insert x l.toFinset)
          obtain ⟨k,f,p,j,t₁⟩ := ih (G+1) i₁ u n (by omega)
          refine ⟨k,f,?_,j,?_⟩
          · rw [List.toFinset_cons]
            exact p.skip i.now s
          rw [List.length_cons]
          exact skipped_time (x := (probe P x l).cost) (by omega) t₁ (by decide)
        | some y =>
          rw [c] at s
          obtain ⟨m,e⟩ := (show y ∈ l.toFinset ∧ Edge P.current x y from s)
          obtain ⟨w₁,w₂,w₃,w₄⟩ := remove_spec y u
          obtain ⟨i₁,j,g₀,p,t₁⟩ := Pack.advance_ok h d i m x₁ e
          rw [← w₁] at i₁
          obtain ⟨k,f,q,j₁,t₂⟩ := ih G i₁ w₂ (w₃.trans n) (by omega)
          rw [j,w₁] at q
          refine ⟨k+1,g₀+f,?_,?_,?_⟩
          · rw [List.toFinset_cons]
            exact Selected.step i.now e m x₁ q
          · rw [Nat.add_mul];omega
          rw [List.length_cons]
          exact taken_time (x := (probe P x l).cost) (p := (remove y l).cost)
            (by omega) t₁ t₂ (by decide) w₃

end
end FastLDMI.Arms.Finish
