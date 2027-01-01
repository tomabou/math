import FastLDMI.Shear.Vector

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

theorem empty_col (d : p.2.2 = L * cut C 1) (i : V) (k : j ∉ C) : p.2.2 i j = 0 := by
  rw [d,Matrix.mul_apply]
  simp [cut,k]

theorem change_on (u : Legal C o) (b : Bool) (M : Matrix V V K) (j : V) :
    change (dir b o) M j = ∑ i ∈ C, dir b o i * M i j := by
  rw [change,← sum_subset (subset_univ C)]
  intro i _ k
  rw [u.zero b k,zero_mul]

def dot (l : List V) (f : V → K) (M : Matrix V V K) (j : V) :=
  fieldSum l fun i => do
    let a ← read f i
    let b ← cell M i j
    fmul a b

def follow (v : Axis V) (C : Finset V) (l : List V) (f : V → K) (M : Matrix V V K) := do
  let g ← Rack.build v C
  Rack.store g (dot l f M)

theorem follow_val (v : Axis V) (u : Legal C o) (b : Bool) (d : p.2.2 = L * cut C 1) :
    (follow v C (listing v C) (dir b o) p.2.2).val = change (dir b o) p.2.2 := by
  ext j
  rw [follow,bind_val,Rack.store_val (Rack.lists ..),change_on u]
  split
  · rw [dot,listed]
    exact sum_congr rfl (fun _ _ => rfl)
  rename_i k
  exact (sum_eq_zero fun i _ => by rw [empty_col d i k,mul_zero]).symm

theorem follow_le (v : Axis V) (C : Finset V) (f : V → K) (M : Matrix V V K) :
    (follow v C (listing v C) f M).time ≤ 200*extent v C := by
  have g (j : V) : (dot (listing v C) f M j).time ≤ 3 + C.card*(15+9) := by
    rw [← len v C]
    exact sum_le _ (n:=15) (fun _ => le_rfl)
  rw [follow,bind_time]
  apply le_trans (Nat.add_le_add (Nat.add_le_add_right (Rack.build_le v C) _)
    (Rack.store_le (Rack.lists v C) g))
  unfold extent; nlinarith


end
end FastLDMI.Shear
