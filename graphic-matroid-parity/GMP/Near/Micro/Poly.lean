import GMP.Near.Short.Write

/-!
# Uniform polynomial bounds on table construction

The parameter `w` is explicit. In particular an address used
during enumeration is unrestricted and may be much larger than
the parameter. Such an address does not qualify as a loop bound
without a separate inequality.
-/

namespace GMP.Near.Micro

def Poly {X : Type} (w t : X → ℕ) :=
  ∃ c d : ℕ, ∀ x, t x ≤ c*(w x+1)^d

namespace Poly

variable {X Y : Type} {w t u : X → ℕ} {v : Y → ℕ}

theorem mono (h : Poly w t) (le : ∀ x, u x ≤ t x) : Poly w u := by
  obtain ⟨c,d,b⟩ := h
  exact ⟨c,d,fun x => (le x).trans (b x)⟩

theorem weaken (h : Poly w t) (le : ∀ x, w x ≤ u x) : Poly u t := by
  obtain ⟨c,d,b⟩ := h
  exact ⟨c,d,fun x => (b x).trans <| Nat.mul_le_mul_left c <|
    Nat.pow_le_pow_left (Nat.add_le_add_right (le x) _) d⟩

theorem change (h : Poly w t) (f : Y → X) (le : ∀ y, w (f y) ≤ v y) :
    Poly v (fun y => t (f y)) := by
  obtain ⟨c,d,b⟩ := h
  exact (show Poly (fun y => w (f y)) (fun y => t (f y))
    from ⟨c,d,fun y => b (f y)⟩).weaken le

theorem const (w : X → ℕ) (k : ℕ) : Poly w (fun _ => k) :=
  ⟨k,0,fun _ => by simp⟩

theorem param (w : X → ℕ) : Poly w w :=
  ⟨1,1,fun _ => by simp⟩

theorem add (a : Poly w t) (b : Poly w u) : Poly w (fun x => t x+u x) := by
  obtain ⟨c,d,p⟩ := a
  obtain ⟨e,f,q⟩ := b
  refine ⟨c+e,d+f,?_⟩
  intro x
  rw [Nat.add_mul]
  exact Nat.add_le_add
    ((p x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_right d f))))
    ((q x).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left f d))))

theorem mul (a : Poly w t) (b : Poly w u) : Poly w (fun x => t x*u x) := by
  obtain ⟨c,d,p⟩ := a
  obtain ⟨e,f,q⟩ := b
  refine ⟨c*e,d+f,?_⟩
  intro x
  rw [Nat.pow_add,Nat.mul_mul_mul_comm]
  exact Nat.mul_le_mul (p x) (q x)

theorem plus (a : Poly w t) (k : ℕ) : Poly w (fun x => t x+k) :=
  a.add (const w k)

theorem times (a : Poly w t) (k : ℕ) : Poly w (fun x => t x*k) :=
  a.mul (const w k)

end Poly

end GMP.Near.Micro
