import NR53.Pile

/-! Price of an original axis found by undoing all stored
lengths, one scalar operation per frame. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Front
variable {F : Type} [Field F] {n : ℕ} {j i : Fin n} {h h' : Pile F} {p : Fin n → ℤ}

def adjust (i j d : ℕ) : ℤ := if i = j then -(d:ℤ) else d

def buried (i : Fin n) (h : Pile F) : ℤ :=
  ∑ k ∈ range h.2.1, adjust i.val (h.2.2 k).2.1 (h.2.2 k).1

def originalPrice (i j : Fin n) (p : ℤ) (h : Pile F) :=
  p + adjust i.val j.val h.1 + buried i h

section
omit [Field F]
theorem buried_eq (i : Fin n) (q : Pile.Same h h') : buried i h = buried i h' := by
  rw [buried,buried,← q.height]
  exact sum_congr rfl fun k e => by rw [q.cells k (mem_range.mp e)]

theorem original_eq (i j : Fin n) (p : ℤ) (q : Pile.Same h h') :
    originalPrice i j p h = originalPrice i j p h' := by
  rw [originalPrice,originalPrice,q.len,buried_eq _ q]

theorem buried_step (i : Fin n) (a : 0 < h.2.1) :
    buried i h = buried i (Pile.pop h) + adjust i.val (Pile.top h).2.1 (Pile.top h).1 := by
  let f := fun k => adjust i.val (h.2.2 k).2.1 (h.2.2 k).1
  change ∑ k ∈ range h.2.1, f k =
      ∑ k ∈ range (h.2.1-1), f k + f (h.2.1-1)
  exact (show ∑ k ∈ range h.2.1, f k = ∑ k ∈ range (h.2.1-1+1), f k by
    rw [Nat.sub_add_cancel a]).trans (sum_range_succ f _)

theorem original_pop (i j k : Fin n) (p : ℤ) (a : 0 < h.2.1) (e : (Pile.top h).2.1 = k.val) :
    originalPrice i j p h =
      originalPrice i k (p + adjust i.val j.val h.1) (Pile.pop h) := by
  rw [originalPrice,originalPrice,buried_step i a,e]
  change _ = p + _ + adjust i.val k.val (Pile.top h).1 + buried i (Pile.pop h)
  omega

end

theorem original_add (i j k : Fin n) (p : ℤ) (d : ℕ) (v : F) (x : Data F) :
    originalPrice i j (p - adjust i.val j.val d) (Pile.add h d k.val v x i.val) =
      originalPrice i k p h := by
  rw [original_pop i j k _ (by simp [Pile.add]) (by simp)]
  change originalPrice i k (p - adjust _ _ d + adjust _ _ d) _ = _
  rw [sub_add_cancel,← original_eq i k _ (Pile.previous h d k.val v x i.val)]

end NR53.Phys
