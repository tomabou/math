import FastLDMI.Meter.Mask

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

variable {n B t : ℕ} {D : Finset V}

def above (t : ℕ) (C : Finset V) (x : Store V K) (i : V) :=
  rank C x i t.succ

def Cap (t : ℕ) (C : Finset V) (x : Store V K) (H : ℕ) :=
  ∀ i ∈ C, above t C x i ≤ H

def value (t n B : ℕ) (C : Finset V) (x : Store V K) := energy n B C (top t C x)
def released (t n B : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) :=
  credit n B C (top t C x) (top t C y) u
def cost (t n B : ℕ) (C : Finset V) (x y : Store V K) (u : ℤ) :=
  work n B C (top t C x) (top t C y) u

theorem value_nonneg (t n B : ℕ) (C : Finset V) (x : Store V K) :
    0 ≤ value t n B C x := energy_nonneg .. 

theorem value_le {H : ℕ} (g : Cap t C x H) (n B : ℕ) :
    value t n B C x ≤ rate n B C * H :=
  energy_le n B fun _ s => by rw [top_height t x s]; exact g _ s

theorem value_small (g : C.card ≤ t) : value t n B C x = 0 := by
  have h : Cap t C x 0 := fun _ _ => (rank_too_large (Nat.lt_succ_of_le g)).le
  exact le_antisymm (by simpa using value_le h n B) (value_nonneg ..)

theorem Cap.change {H r : ℕ} (z : Cap t C x H) (s : Shift C x y r) :
    Cap t C y (H+r) := by
  intro i g
  exact (rank_shift (Nat.succ_pos t) (Int.ofNat_nonneg _) s g).trans
    (by rw [Nat.cast_add]; exact add_le_add_left (z i g) _)

theorem released_nonneg (t n B : ℕ) (s : 0 ≤ u) (z : Shift C x y u) :
    0 ≤ released t n B C x y u := credit_nonneg n B s (z.top t s)

theorem value_lift (g : t < C.card) (a : 0 < u) (z : Lift C x y u) :
    value t n B C y = value t n B C x + rate n B C * u :=
  (sub_eq_zero.mp (credit_lift n B a (z.top a.le g))).symm

theorem same_scope (s : C ⊆ D) (r : i ∈ C)
    (w : ∀ j ∈ C, joint x i j = joint y i j)
    (v : ∀ j ∈ D, j ∉ C → joint y i j = 0) :
    above t C x i = above t D y i ∧
    tall B C (top t C x) i = tall B D (top t D y) i ∧
    volume C (top t C x) i = volume D (top t D y) i := by
  have q := rank_scope (Nat.succ_pos t) s w v
  have a : ∀ j ∈ C, joint (top t C x) i j = joint (top t D y) i j := by
    intro j b
    rw [top_joint t x r,top_joint t y (s r),w j b,q]
  have b : ∀ j ∈ D, j ∉ C → joint (top t D y) i j = 0 := by
    intro j h e
    rw [top_joint t y (s r),v j h e,min_eq_left (rank_nonneg ..)]
  exact ⟨q,tall_scope s r a b,volume_scope s a b⟩


end
end FastLDMI.Meter
