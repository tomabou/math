import FastLDMI.External.Action

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.External
open Arbor Polar Isle Unroll Small Shear Batched Pulse Small.Code
noncomputable section
variable {V K W U : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
  [Fintype W] [DecidableEq W] [Fintype U] [DecidableEq U]
  {C D : Finset V} {P Q : Input V K} {h i j : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {r s : List (Event V K)}
  {t n B c k β : ℕ} {e : U → V} {φ : Finset V → Bool} {m : V → V}
  {A : Matrix V W K} {E F H : Matrix W V K} {b : Bool}
  {v : Axis V} {w : Axis W} {G : MM.Kernels} {p : Packet V W K}
  {o : W → V → Pulse K}

def term (L M : Matrix V V K) (i j k : V) := do
  let a ← cell L i k
  let b ← cell M k j
  fmul a b

def times (v : Axis V) (C : Finset V) (L M : Matrix V V K) := do
  let l ← collect v C
  slab v v C C (fun i j => fieldSum l (term L M i j))

theorem times_val (v : Axis V) (C : Finset V) (L M : Matrix V V K) (s : Span (inside C) e) :
    (times v C L M).val.submatrix e e = L.submatrix e e * M.submatrix e e := by
  ext i j
  have a : e i ∈ C ∧ e j ∈ C := ⟨s.mem _,s.mem _⟩
  rw [times,bind_val,submatrix_apply,slab_val,if_pos a,Matrix.mul_apply]
  change (fieldSum (listing v C) _).val = _
  rw [listed,← local_sum s];rfl

theorem times_le (u : Rate v w G K C D n β) (c : ℕ) (L M : Matrix V V K) :
    (times v C L M).time ≤ 1550*unit c β n C D := by
  have y (i j : V) : (fieldSum (listing v C) (term L M i j)).time ≤
      3+C.card*(19+9) := by
    rw [← len v C];exact Small.Code.sum_le _ (n:=19) (fun _ => le_rfl)
  rw [times,bind_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right (collect_le ..) _)
    (square_time _ _ (fun i _ j _ => y i j)))
  apply le_trans _ (Nat.mul_le_mul_left _ (u.data c))
  have h := u.size.cut_le
  have r := u.size.ground
  have p := u.size.nontrivial
  have a := u.size.positive
  nlinarith [Nat.le_mul_of_pos_right n a,Nat.mul_le_mul_right C.card h]

def sandwich (v : Axis V) (C : Finset V) (L A M : Matrix V V K) := do
  let B ← times v C L A
  times v C B M

theorem sandwich_le (u : Rate v w G K C D n β) (c : ℕ) (L A M : Matrix V V K) :
    (sandwich v C L A M).time ≤ 3200*unit c β n C D := by
  rw [sandwich,bind_time]
  have := times_le u c L A
  have := times_le u c (times v C L A).val M
  have := u.pos c
  omega


end
end FastLDMI.External
