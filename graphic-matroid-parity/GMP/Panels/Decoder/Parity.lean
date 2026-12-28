import GMP.Panels.Decoder.Odd

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}


namespace Odd

variable {key : Fin p → ℕ}

def parity (key : Fin p → ℕ) (x : ℕ) := ∑ i, one (key i) x
def counted (key : Fin p → ℕ) (k x : ℕ) := part (fun i => one (key i) x) k

theorem touched {x : ℕ} (hit : parity key x ≠ 0) : ∃ i, key i = x := by
  by_contra no
  exact hit (sum_eq_zero (fun i _ => ite_eq_right fun e => no ⟨i,e⟩))

theorem parity_perm (key : Fin p → ℕ) (π : Equiv.Perm (Fin p)) :
    parity (key ∘ π) = parity key :=
  funext fun x => Equiv.sum_comp π (fun j => one (key j) x)

theorem earlier (order : Monotone key) (i : Fin p) (x : ℕ)
    (seen : counted key i.val x ≠ 0) : x ≤ key i := by
  by_contra bad
  apply seen
  unfold counted part
  apply sum_eq_zero
  intro j old
  have lt : j < i := (mem_filter.mp old).2
  have ne : key j ≠ x := fun eq => bad (eq ▸ order lt.le)
  exact ite_eq_right ne

theorem count_last (key : Fin p → ℕ) : counted key p = parity key :=
  funext fun _ => part_last _

theorem seed (key : Fin p → ℕ) (s : ℕ) : Ready (counted key 0) s 0 :=
  ⟨by simp,by simp [counted,part_zero]⟩

theorem count_step (order : Monotone key) {s a : ℕ} (i : Fin p)
    (old : Ready (counted key i.val) s a) :
    Ready (counted key (i.val+1)) s (step s a (key i)) := by
  have eq : counted key (i.val+1) = flip (counted key i.val) (key i) :=
    funext fun x => part_next (fun j => one (key j) x) i
  rw [eq]
  exact old.next (earlier order i)

end Odd

end GMP.Panels.Decoder
