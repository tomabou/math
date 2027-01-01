import FastLDMI.Window.Charge.Start

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j h : V} {l w : List V} {n k : ℕ} {q : V → ℤ} {c : ℤ}

/-! # Linear-time merge of two index lists by a scalar key -/

def testKey (q : V → ℤ) (i j : V) := decide (q i ≤ q j)

def weave (q : V → ℤ) : ℕ → List V → List V → Result (List V)
  | 0,_,_ => ⟨[],steps [.read,.jump,.write]⟩
  | _+1,[],w => ⟨w,steps [.read,.jump,.read,.jump,.read,.write]⟩
  | _+1,l,[] => ⟨l,steps [.read,.jump,.read,.jump,.read,.jump,.read,.write]⟩
  | n+1,i::l,j::w =>
    let p := testKey q i j
    let m := if p then weave q n l (j::w) else weave q n (i::l) w
    ⟨(if p then i else j)::m.value,m.cost+steps [
      .read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,
      .read,.read,.jump,.read,.read,.read,.read,.read,.jump,.read,.jump,.write,.write,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem weave_spec (q : V → ℤ) (h : l.length+w.length < n) :
    (weave q n l w).value = l.merge w (testKey q) ∧
      (weave q n l w).cost ≤ 8 + 26*(l.length+w.length) := by
  induction n generalizing l w with
  | zero => omega
  | succ n ih =>
    rcases l with _|⟨i,l⟩
    · simp [weave,List.merge,steps]; omega
    rcases w with _|⟨j,w⟩
    · simp [weave,List.merge,steps]
    simp only [List.length_cons] at h
    rw [weave,List.merge]
    by_cases u : testKey q i j = true
    · obtain ⟨a,b⟩ := ih (l:=l) (w:=j::w) (by simp; omega)
      simp only [u,if_true,a,steps,List.length_cons,List.length_nil,true_and]
      rw [List.length_cons] at b
      omega
    obtain ⟨a,b⟩ := ih (l:=i::l) (w:=w) (by simp; omega)
    have w₀ := Bool.eq_false_iff.mpr u
    simp only [w₀,Bool.false_eq_true,if_false,a,steps,List.length_cons,List.length_nil,true_and]
    rw [List.length_cons] at b
    omega

end
end FastLDMI.Gliding
