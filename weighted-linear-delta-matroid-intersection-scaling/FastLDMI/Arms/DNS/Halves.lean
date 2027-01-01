import FastLDMI.Arms.DNS.Cells
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Scalar copying and bisecting a linked list -/

variable {A : Type}

def paste (q : List A) : List A → Measured (List A)
  | [] => ⟨q,steps [.read,.jump,.read,.write]⟩
  | x :: l =>
    let r := paste q l
    ⟨x :: r.result,r.time+steps [.read,.jump,.read,.jump,.read,.read,.write,.write,.add,.write]⟩

theorem paste_result (q l : List A) : (paste q l).result = l ++ q := by
  induction l <;> simp [paste, *]

theorem paste_time (q l : List A) : (paste q l).time = 4+10*l.length := by
  induction l <;> simp [paste,steps, *]
  omega

def bisect (l : List A) : List A → Measured (List A × List A)
  | [] => ⟨([],l),steps [.read,.jump,.read,.write,.write]⟩
  | [_] => ⟨([],l),steps [.read,.jump,.read,.jump,.read,.write,.write]⟩
  | _ :: _ :: rest =>
    match l with
    | [] => ⟨([],[]),steps [.read,.jump,.read,.jump,.read,.jump,.write,.write]⟩
    | x :: xs =>
      let p := bisect xs rest
      ⟨(x :: p.result.1,p.result.2),p.time+
        steps [.read,.jump,.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.write,.write,
          .add,.write,.write,.write]⟩

theorem bisect_result (l r : List A) (m : r.length ≤ 2*l.length) :
    (bisect l r).result = (l.take (r.length/2),l.drop (r.length/2)) := by
  induction r using List.twoStepInduction generalizing l with
  | nil => simp [bisect]
  | singleton => simp [bisect]
  | cons_cons x y r ih =>
    cases l with
    | nil => simp at m
    | cons z l =>
      simp only [List.length_cons] at m
      simp [bisect,ih l (by omega),show (r.length+1+1)/2 = r.length/2+1 by omega]

theorem bisect_time (l r : List A) :
    (bisect l r).time ≤ 7+10*r.length := by
  induction r using List.twoStepInduction generalizing l with
  | nil => simp [bisect,steps]
  | singleton => simp [bisect,steps]
  | cons_cons x y r ih =>
    cases l with
    | nil => simp [bisect,steps];omega
    | cons z l =>
      have m := ih l
      simp only [bisect,steps,List.length_cons,List.length_nil];omega

structure Halves (l : List A) (n : ℕ) (p : List A × List A) : Prop where
  split : p.1 ++ p.2 = l
  left : 0 < p.1.length
  right : 0 < p.2.length
  left_le : p.1.length ≤ 2^n
  right_le : p.2.length ≤ 2^n

theorem halves {l : List A} (a : 1 < l.length) (b : l.length ≤ 2^(n+1)) :
    Halves l n (bisect l l).result := by
  rw [bisect_result _ _ (by omega)]
  rw [pow_succ] at b
  constructor
  · exact List.take_append_drop _ _
  all_goals simp only [List.length_take,List.length_drop];omega

end FastLDMI.Arms.DNS
