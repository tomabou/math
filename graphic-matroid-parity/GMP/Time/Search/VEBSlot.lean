import GMP.Time.Search.StackEq

/-!
# Static address ranges for a van Emde Boas index

At a node of universe B², two cells store its extrema. One region
of B² cells serves as a summary. B further regions of B² cells are
available for the B clusters. No initialization loop over the address
space is needed. Scalars are ordinary ranks and addresses.
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def radix : ℕ → ℕ
  | 0 => 2
  | h+1 => radix h * radix h

def space (h : ℕ) := radix h * radix h

def sector (p b i : ℕ) := p + 2 + (b*b)*i

def Within (p h i : ℕ) := p ≤ i ∧ i < p + space h

def EqualOn (a b : ℕ → ℕ) (p h : ℕ) := ∀ i, Within p h i → a i = b i

def Apart (a b : ℕ → ℕ) (p h : ℕ) := ∀ i, ¬Within p h i → a i = b i

variable {p h i j k q x t : ℕ} {a b c : ℕ → ℕ}

theorem radix_two (h : ℕ) : 2 ≤ radix h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact (show 2 ≤ 2*2 by decide).trans (Nat.mul_le_mul ih ih)

theorem radix_pos (h : ℕ) : 0 < radix h := Nat.lt_of_succ_lt (radix_two h)

theorem room (h : ℕ) : 2 ≤ space h := radix_two (h+1)

theorem capacity (h : ℕ) :
    2 + space h * (radix h + 1) ≤ space (h+1) := by
  have e := radix_two h
  have d : radix h + 2 ≤ radix h * radix h := by
    have := Nat.mul_le_mul_left (radix h) e
    omega
  calc
    _ ≤ space h + space h * (radix h + 1) := Nat.add_le_add_right (room h) _
    _ = space h * (radix h + 2) := by rw [Nat.mul_succ _ (radix h + 1),Nat.add_comm]
    _ ≤ space (h+1) := Nat.mul_le_mul_left (space h) d

theorem lower (p b i : ℕ) : p+2 ≤ sector p b i := Nat.le_add_right _ _

theorem sector_bound (p : ℕ) (hi : i ≤ radix h) :
    sector p (radix h) i + space h ≤ p + space (h+1) := by
  have le := Nat.mul_le_mul_left (space h) (Nat.succ_le_succ hi)
  change space h * (i+1) ≤ space h * (radix h+1) at le
  rw [Nat.mul_succ] at le
  have := capacity h
  unfold sector
  change p + 2 + space h * i + space h ≤ _
  omega

theorem sep (p h : ℕ) (lt : i < j) :
    sector p (radix h) i + space h ≤ sector p (radix h) j := by
  have := Nat.mul_le_mul_left (space h) lt
  rw [Nat.mul_succ] at this
  rw [sector,sector,Nat.add_assoc]
  exact Nat.add_le_add_left this _

theorem Within.parent (v : Within (VEB.sector p (radix h) i) h x) (hi : i ≤ radix h) :
    Within p (h+1) x :=
  ⟨(Nat.le_add_right p 2).trans ((lower ..).trans v.1),v.2.trans_le (sector_bound p hi)⟩

theorem Within.not_neighbor (v : Within (sector p (radix h) i) h x) (ne : i ≠ j) :
    ¬ Within (sector p (radix h) j) h x := by
  intro u
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact (v.2.trans_le ((sep p h lt).trans u.1)).false
  exact (u.2.trans_le ((sep p h gt).trans v.1)).false

theorem Apart.trans (ab : Apart a b p h) (bc : Apart b c p h) : Apart a c p h :=
  fun i u => (ab i u).trans (bc i u)

theorem Apart.neighbor (ab : Apart a b (sector p (radix h) i) h) (ne : i ≠ j) :
    EqualOn a b (sector p (radix h) j) h := fun x h => ab x (h.not_neighbor ne.symm)

theorem Apart.up (ab : Apart a b (sector p (radix h) i) h) (hi : i ≤ radix h) :
    Apart a b p (h+1) := fun x v => ab x (fun w => v (w.parent hi))

theorem Apart.extrema (ab : Apart a b (sector p (radix h) i) h) :
    a p = b p ∧ a (p+1) = b (p+1) := by
  have := lower p (radix h) i
  exact ⟨ab _ (by unfold Within; omega),ab _ (by unfold Within; omega)⟩

end GMP.Search.VEB

