import FastLDMI.DTree.Compare

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # One block of heavy alternatives and all light alternatives -/

open Arms.Dag MM Blocking.Emit
namespace Match
variable {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {p : Finset T} {q : Finset V} {t : Finset T} {s : Finset V}
    {α : P → T} {β : Q → V} {A : LDMI.Mat (Axes T V) K}

variable {m n : ℕ}

variable [DecidableEq K] {f : Access T V K} {γ : Fin m → T} {δ : Fin n → V}

variable {u : List T} {l w : List V} {r : ℕ}


def cutAt : ℕ → List V → Result (List V × List V)
  | 0,w => ⟨([],w),steps [.read,.jump,.read,.write,.write]⟩
  | _+1,[] => ⟨([],[]),steps [.read,.jump,.read,.jump,.write,.write]⟩
  | b+1,i::w =>
    let x := cutAt b w
    ⟨(i::x.value.1,x.value.2),x.cost+steps [.read,.jump,.read,.jump,.read,.read,.read,
      .jump,.read,.read,.read,.write,.write,.write]⟩

omit [Fintype V] [DecidableEq V] in
theorem cutAt_ok (b : ℕ) (w : List V) :
    (cutAt b w).value = (w.take b,w.drop b) ∧ (cutAt b w).cost ≤ 6+14*b := by
  induction b generalizing w with
  | zero => simp [cutAt,steps]
  | succ b ih =>
    cases w with
    | nil => simp [cutAt,steps]
    | cons i w =>
      obtain ⟨e,t⟩ := ih w
      simp [cutAt,steps,e]
      omega

def group (u : List T) (l : List V) (f : Access T V K) (w : List V) :=
  let a := Seq.join l w
  let y := named u a.value f
  (⟨y.value,a.cost+y.cost+steps [.read,.read,.jump,.read,.read,.read,.jump,.write]⟩ :
    Result (Option (Win T V)))

private theorem group_aux {n h t j : ℕ} (a : h ≤ n+1) (b : t ≤ 2)
    (c : j ≤ 701000000*(t+(h+n)+1)^2) : 3+8*h+j+8 ≤ 11500000000*(n+1)^2 := by
  have r : t+(h+n)+1 ≤ 4*(n+1) := by omega
  nlinarith [Nat.pow_le_pow_left r 2]

theorem group_ok (a : u.Nodup) (b : u.length ≤ 2)
    (c : (w++l).Nodup) (d : w.length ≤ l.length+1)
    (e : Serves f A) (t : Alt A) :
    Correct A u.toFinset (w.toFinset ∪ l.toFinset) (group u l f w).value ∧
    (group u l f w).cost ≤ 11500000000*(l.length+1)^2 := by
  obtain ⟨h,k⟩ := named_ok a c e t
  rw [List.toFinset_append] at h
  rw [List.length_append] at k
  unfold group
  rw [Seq.join_eq]
  exact ⟨h,group_aux d b k⟩

omit [Fintype V] [DecidableEq V] in
theorem leave {l q w : List V} (n : (w++l).Nodup) (r : List.Sublist q w) : (q++l).Nodup :=
  n.sublist (r.append_right l)

end Match

end
end FastLDMI.DTree
