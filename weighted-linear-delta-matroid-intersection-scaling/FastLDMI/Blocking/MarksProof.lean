import FastLDMI.Blocking.Marks

namespace FastLDMI.Blocking.Root.Marks
open MM

variable (K : Type) [Field K] [DecidableEq K] {n : ℕ} (s : Shape n)

theorem reset_eq : s.marked (reset K s).value = s.blank := by
  induction s with
  | base n => simp only [reset,Term.run_eq,Shape.marked,blank_val]; rfl
  | step s n ih => simp only [reset,Term.run_eq,Shape.marked,blank_val,ih]; rfl

theorem enter_eq (t : s.Masks) (z : Move s) :
    s.marked (enter K s t z).value = s.join (s.take z.1 z.2) (s.marked t) := by
  induction s with
  | base n => simp only [enter,Term.run_eq,Shape.marked,add_val]; rfl
  | step s n ih => simp only [enter,Term.run_eq,Shape.marked,add_val,ih]; rfl

theorem collect_eq (L : List (Move s)) : s.marked (collect K s L).value = s.used L := by
  induction L with
  | nil => exact reset_eq K s
  | cons a L ih =>
    simp only [collect,enter_eq,Shape.used]
    rw [← ih]

theorem reset_le : (reset K s).cost ≤ 10*s.size := by
  induction s with
  | base n =>
    simp only [reset,Term.run_eq,blank_work,Shape.size]
    omega
  | step s n ih =>
    simp only [reset,Term.run_eq,blank_work,Shape.size]
    omega

theorem enter_le (t : s.Masks) (z : Move s) : (enter K s t z).cost ≤ 50*s.size := by
  induction s with
  | base n =>
    simp only [enter,Term.run_eq,add_work,Shape.size]
    omega
  | step s n ih =>
    have := ih t.1 (z.2.2,z.2.1)
    simp only [enter,Term.run_eq,add_work,Shape.size]
    omega

theorem collect_le (L : List (Move s)) : (collect K s L).cost ≤ 55*s.size*(L.length+1) := by
  have := s.positive
  induction L with
  | nil =>
    simp only [collect,List.length_nil,Nat.zero_add,Nat.mul_one]
    have := reset_le K s
    omega
  | cons a L ih =>
    have := enter_le K s (collect K s L).value a
    simp only [collect,List.length_cons]
    rw [Nat.mul_add _ _ 1,Nat.mul_one]
    omega

def count : List (Move s) → Result ℕ
  | [] => ⟨0,1+1⟩
  | _::L =>
    let x := count L
    ⟨x.value+1,1+1+x.cost+1⟩

theorem count_eq (L : List (Move s)) : count s L = ⟨L.length,2+3*L.length⟩ := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [count,ih,List.length_cons]
    simp only [Result.mk.injEq,true_and]
    omega

end FastLDMI.Blocking.Root.Marks
