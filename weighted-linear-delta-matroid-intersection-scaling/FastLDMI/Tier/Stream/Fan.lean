import FastLDMI.Tier.Stream.Number
import FastLDMI.Tier.Stream.Insert

/-! # A single basis row on the physical prefix of the grid -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material


def base (e : V ≃ Fin m) (s : Entry V K) := s.item.row ∘ e.symm
def ray (e : V ≃ Fin m) (s : Entry V K) := residualRow (e s.origin) (base e s)

def area (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) :=
  if h : i.val < m then decide (e.symm ⟨i.val,h⟩ ∈ s.item.scope) else false

def spread (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) :=
  if h : i.val < m then ray e s ⟨i.val,h⟩ else 0

def gate (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) : Instruction K (m+n) :=
  .ordinary (Fin.castAdd n (e s.origin)) (spread n e s) (area n e s)

def linear (e : V ≃ Fin m) (s : Entry V K) := fan (e s.origin) (base e s)

section
omit [Fintype V]

theorem linear_unit (e : V ≃ Fin m) (a : Good s) : IsUnit (linear e s).det := by
  apply fan_unit
  simpa [base] using a.row

theorem support (e : V ≃ Fin m) (a : Good s) {i : Fin m} (h : ray e s i ≠ 0) :
    e.symm i ∈ s.item.scope := by
  by_contra u
  have v : e s.origin ≠ i := by rintro rfl; exact u (by simp [a.origin])
  exact h ((row_away v _).trans (a.localRow _ u))

theorem gate_regular (n : ℕ) (a : Good s) (u : Packed e s) :
    (gate n e s).Regular := by
  constructor
  · intro i j k b c x y
    change area n e s i = true at x
    change area n e s k = true at y
    change area n e s j = true
    by_cases z : k.val < m
    · have r : j.val < m := lt_of_le_of_lt c z
      have p : i.val < m := lt_of_le_of_lt b r
      rw [area,dif_pos p,decide_eq_true_eq] at x
      rw [area,dif_pos z,decide_eq_true_eq] at y
      rw [area,dif_pos r,decide_eq_true_eq]
      exact u _ _ _ b c x y
    simp [area,z] at y
  · intro _ i v
    change spread n e s i ≠ 0 at v
    change area n e s i = true
    by_cases z : i.val < m
    · rw [spread,dif_pos z] at v
      rw [area,dif_pos z,decide_eq_true_eq]
      exact support e a v
    simp [spread,z] at v

omit [DecidableEq V] in
theorem gate_decode (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :
    Pending.decode (fork (Fin.castAdd n (e s.origin)) (spread n e s)) =
      act (Fin n) (linear e s) := by
  have x (u : Fin n) (i : Fin m) : Fin.castAdd n i ≠ Fin.natAdd m u := by
    intro eq; have t := congrArg Fin.val eq; simp at t; omega
  have y (u : Fin n) (i : Fin m) := Ne.symm (x u i)
  have z (u : Fin n) : ¬m+u.val < m := by omega
  unfold linear
  rw [← row_fork]
  ext i j
  cases i <;> cases j <;>
    simp [Pending.decode,fork_cell,spread,act,x,y,z,one_apply,ray]

theorem gate_exact (G : Sq K (m+n)) (e : V ≃ Fin m) (s : Entry V K) :
    Pending.decode (Instruction.apply G (gate n e s)) =
      (act (Fin n) (linear e s))ᵀ * Pending.decode G * act (Fin n) (linear e s) := by
  rw [gate,Instruction.apply,Pending.decode_mul,Pending.decode_mul,
    Pending.decode_transpose,gate_decode]

end

end
end FastLDMI.Tier.Stream
