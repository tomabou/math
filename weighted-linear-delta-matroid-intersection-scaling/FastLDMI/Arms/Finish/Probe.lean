import FastLDMI.Arms.Finish.Patch
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Scalar scan of the current row, restricted to the active suffix -/

variable {P Q : Pack V K}


def probe (P : Pack V K) (x : V) : List V → Result (Option V)
  | [] => ⟨none,steps [.read,.jump,.write]⟩
  | y :: l =>
    let e := entry P.base x y P.patches
    if e.value = 0 then
      let z := probe P x l
      ⟨z.value,e.cost+z.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.jump,
        .read,.jump,.read,.read,.read,.jump,.write]⟩
    else
      ⟨some y,e.cost+steps [.read,.jump,.read,.read,.read,.read,.read,.jump,
        .read,.jump,.read,.write]⟩

def Answer (P : Pack V K) (x : V) (l : List V) : Option V → Prop
  | none => ∀ y ∈ l.toFinset, P.current x y = 0
  | some y => y ∈ l.toFinset ∧ Edge P.current x y

omit [Fintype V] in
theorem probe_ok (P : Pack V K) (x : V) (l : List V) :
    Answer P x l (probe P x l).value ∧
    (probe P x l).cost ≤ 3+(21+26*P.patches.length)*l.length := by
  induction l with
  | nil => exact ⟨by simp [probe,Answer],le_rfl⟩
  | cons y l ih =>
    obtain ⟨o,t⟩ := ih
    simp only [probe]
    split
    next h =>
      constructor
      · cases e : (probe P x l).value with
        | none =>
          rw [e] at o
          intro i a
          rw [List.toFinset_cons] at a
          rcases mem_insert.mp a with rfl|g
          · exact h
          exact o i g
        | some z =>
          rw [e] at o
          exact ⟨by rw [List.toFinset_cons];exact mem_insert_of_mem o.1,o.2⟩
      simp only [entry_cost,steps,List.length_cons,List.length_nil]
      nlinarith
    next h =>
      exact ⟨⟨by simp,h⟩,by
        simp only [entry_cost,steps,List.length_cons,List.length_nil]
        nlinarith [Nat.zero_le (P.patches.length*l.length)]⟩

def toll (n b : ℕ) : ℕ := 1000*(n+1)*b

omit [Fintype V] in
theorem toll_le (x : V) (a : P.patches.length < b) (z : l.length ≤ n) :
    (probe P x l).cost + (3 + 12*l.length) + 300*(n+1)*b + 50 ≤ toll n b := by
  have u := (probe_ok P x l).2
  have j := Nat.mul_le_mul a.le z
  have k := Nat.mul_le_mul_left n (Nat.zero_lt_of_lt a)
  unfold toll
  nlinarith

theorem blank_le (d : Axis V) (a : 0 < b) :
    (blank d).cost + 10 ≤ toll d.len b := by
  unfold toll
  nlinarith [(blank_spec d).2,Nat.mul_le_mul_left d.len a]

end
end FastLDMI.Arms.Finish
