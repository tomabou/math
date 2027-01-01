import FastLDMI.Parcel.Budget
import FastLDMI.Window.Class.Sort

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {J : Fin a → V} {Y : Fin k → Term V W K}
  {q : V → ℤ}
variable {δ : V → K} {s : List (List V)} {u : Term V W K} {f g : ℤ → ℕ} {x y : ℤ}
variable {M D R p : ℕ}
variable [DecidableEq K]

def plan (v : Axis V) (C : Finset V) (q : V → ℤ) (z : ℕ) := do
  let u ← collect v C
  let l ← invoke (Gliding.sort q u)
  chunks z l

structure Ready (q : V → ℤ) (C : Finset V) (z : ℕ) (s : List (List V)) : Prop where
  order : Ordered q s
  index : Hunt.Code.Order C s.flatten
  width : ∀ u ∈ s, u.length ≤ z
  count : z*s.length ≤ C.card+z

theorem ready (v : Axis V) (C : Finset V) (q : V → ℤ) (p : 0 < z) :
    Ready q C z (plan v C q z).val := by
  have o := Hunt.Code.order_collect v C
  obtain ⟨⟨y,t⟩,_⟩ := Gliding.sort_ok q (collect v C).val
  have a := groups (Gliding.sort q (collect v C).val).value p
  rw [plan,bind_val,bind_val,invoke_val]
  refine ⟨?_,?_,a.bound,?_⟩
  · rw [Ordered,a.flat]; exact t
  · rw [a.flat]; exact ⟨y.nodup_iff.mpr o.nodup,fun i => y.mem_iff.trans (o.mem i)⟩
  simpa only [y.length_eq,o.length] using a.cost

theorem card_bits (v : Axis V) (C : Finset V) : C.card.log2+1 ≤ v.len.log2+1 := by
  by_cases p : C.card = 0
  · simp [p]
  have c : C.card ≤ v.len := by rw [v.length_eq]; exact card_le_univ _
  exact (Nat.log2_lt p).mpr (c.trans_lt (Nat.lt_log2_self (n:=v.len)))

theorem plan_le (v : Axis V) (C : Finset V) (q : V → ℤ) (z : ℕ) :
    (plan v C q z).time ≤ 60+v.len*27+110*(v.len.log2+1)*C.card+50*C.card := by
  rw [plan,bind_time,bind_time,invoke_time,invoke_val]
  have o := Hunt.Code.order_collect v C
  obtain ⟨⟨y,t⟩,u⟩ := Gliding.sort_ok q (collect v C).val
  have a := chunks_le z (Gliding.sort q (collect v C).val).value
  rw [y.length_eq,o.length] at a
  rw [o.length] at u
  have := Nat.mul_le_mul_right C.card (Nat.mul_le_mul_left 110 (card_bits v C))
  have := collect_le v C
  omega


end
end FastLDMI.Parcel
