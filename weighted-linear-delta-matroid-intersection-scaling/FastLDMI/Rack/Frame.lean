import FastLDMI.Rack.Build

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Rack
open Pulse
noncomputable section
variable {V K U : Type} [DecidableEq V] {n k t : ℕ} {C J : Finset V} {l : List V} {i j h : V}

variable [Zero K] {p : V → V → Pulse K} {u w : Guide V}

def strip (v : Axis V) (C J : Finset V) (u w : Guide V) (z : V → K)
    (p : V → V → Pulse K) (i : V) := do
  let a ← bit C i
  let b ← bit J i
  test a (fun _ => test b (fun _ => store u (p i)) (fun _ => store w (p i))) (fun _ => ref z)

def frame (v : Axis V) (C J : Finset V) (p : V → V → Pulse K) := do
  let u ← build v C
  let w ← build v J
  let z ← tab v (fun _ => ref (0:K))
  let t ← tab v (strip v C J u w z p)
  ref (Matrix.of t)

def Frame (C J : Finset V) (M : Matrix V V K) :=
  ∀ {i j}, M i j ≠ 0 → i ∈ C ∧ j ∈ C ∧ (i ∈ J ∨ j ∈ J)

theorem strip_val (v : Axis V) (r : Lists u C) (s : Lists w J)
    (p : V → V → Pulse K) (i j : V) :
    (strip v C J u w (fun _ => 0) p i).val j =
    if i ∈ C then
      if i ∈ J then (if j ∈ C then (p i j).val else 0) else
      if j ∈ J then (p i j).val else 0
    else 0 := by
  simp only [strip,bind_val,test_val,bit,decide_eq_true_eq,ref_val]
  split_ifs <;> first | rfl | simp_all only [store_val r,store_val s,if_false,if_true,
    not_false_eq_true]

theorem strip_le (v : Axis V) (r : Lists u C) (s : Lists w J) (z : V → K)
    (t : ∀ i j, (p i j).time ≤ n) (i : V) :
    (strip v C J u w z p i).time ≤ 14 +
      (if i ∈ C then (J.card+1)*(n+32) else 0) +
      (if i ∈ J then (C.card+1)*(n+32) else 0) := by
  simp only [strip,bind_time,test_time,bit,decide_eq_true_eq,ref_time]
  have := store_le r (t i)
  have := store_le s (t i)
  split_ifs <;> omega

variable [Fintype V]
theorem frame_val (v : Axis V) {M : Matrix V V K} (a : Frame C J M)
    (e : ∀ i j, (p i j).val = M i j) : (frame v C J p).val = M := by
  ext i j
  simp only [frame,bind_val,tab_val,ref_val,of_apply,strip_val v (lists v C) (lists v J),e]
  by_cases y : M i j = 0
  · simp [y]
  obtain ⟨b,c,g⟩ := a y
  simp only [if_pos b,if_pos c]
  split
  · rfl
  · exact if_pos (g.resolve_left (by assumption))

theorem fill_le (v : Axis V) (r : Lists u C) (s : Lists w J) (z : V → K)
    (t : ∀ i j, (p i j).time ≤ n) :
    (tab v (strip v C J u w z p)).time ≤
      20*(v.len+1)+(C.card*(J.card+1) + J.card*(C.card+1))*(n+32) := by
  have a := tab_bound v _ (strip_le v r s z t)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,filter_mem_eq_inter,
    filter_mem_eq_inter,univ_inter,univ_inter,sum_const,sum_const,sum_const,card_univ,
    ← v.length_eq] at a
  simp only [smul_eq_mul] at a
  rw [Nat.add_mul,Nat.mul_assoc C.card,Nat.mul_assoc J.card]
  omega

theorem frame_le (v : Axis V) (C J : Finset V) (t : ∀ i j, (p i j).time ≤ n) :
    (frame v C J p).time ≤ (200+2*(n+32))*(v.len+1+C.card*J.card) := by
  simp only [frame,bind_time,tab_val,ref_time,ref_val]
  have a := fill_le v (lists v C) (lists v J) (fun _ => 0) t
  have b := tab_le v (p:=fun _ => ref (0:K)) (n:=1) (fun _ => le_rfl)
  have := build_le v C
  have := build_le v J
  have c : C.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _
  have j : J.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _
  have h : C.card*(J.card+1) + J.card*(C.card+1) ≤ 2*(v.len+1+C.card*J.card) := by
    rw [Nat.mul_add C.card,Nat.mul_add J.card,Nat.mul_comm J.card C.card]; omega
  have w := Nat.mul_le_mul_right (n+32) h
  rw [Nat.add_mul 200,Nat.mul_right_comm 2 (n+32)]
  omega


end
end FastLDMI.Rack
