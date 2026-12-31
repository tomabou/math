import NR53.MarkBound
import NR53.LabelCode
import NR53.ScanIds
import NR53.PreimageNames

/-! The tops of the segments themselves form a laminar tree. Every fine lowest common ancestor lies in the coarse class returned by that tree. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Contacts
open Finset
variable {I H : Type} [DecidableEq I] {A : Finset (Finset I)} {M X Y : Finset I} {a i : I}
variable [Fintype I] {S : H → Finset I} {p : H → I} {side : I → Bool} {x y z : H}
variable [Fintype H]
namespace Marked

section
variable (h : Marked S M p side)

abbrev Group (S : H → Finset I) (M : Finset I) (p : H → I) (side : I → Bool) :=
  ↥(classes S M p side)

def key (S : H → Finset I) (M : Finset I) (p : H → I) (side : I → Bool)
    (x : H) : Group S M p side :=
  ⟨stamp S M p side x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩

local notation "K" => key S M p side

end

/-! Encode a marked trace as separate bits. Refinement uses bounded intermediate indices. The final representative lies at the upper end in any child-first numbering. -/
section

abbrev FormData := (ℕ × ℕ) × Mem Bool × Mem (Mem Bool)

variable {w : FormData} {n i j : ℕ}

end

/-! The computed label is the input number of the actual maximal node of the class. -/
section
variable {w : FormData} {e : H ≃ Fin w.1.1} {l : Fin w.1.2 ≃ ↥M}
  {h : Marked S M p side}
local notation "K" => key S M p side

section

structure File (h : Marked S M p side) (w : FormData) (e : H ≃ Fin w.1.1)
    (l : Fin w.1.2 ≃ ↥M) : Prop where
  ordered : ∀ x y, S x ⊆ S y → (e x).val ≤ (e y).val
  tag : ∀ x, w.2.1 (e x).val = side (p x)
  test : ∀ i x, w.2.2 i.val (e x).val = true ↔ (l i).val ∈ S x

namespace File
variable (f : File h w e l)
include f

end File

end

/-! The enumerated positions are exactly the segment tops, without repetition, in increasing child-first order. -/
section

theorem sorted_enum (f : ℕ → Bool) (n i j : ℕ) (v : i < j)
    (l : j < (enumerate f n).1) : (enumerate f n).2 i < (enumerate f n).2 j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    let q := enumerate f n
    have r : enumerate f (n+1) = if f n then pushId n q else q := rfl
    rw [r] at l ⊢
    by_cases m : f n = true
    · rw [ite_eq_left m] at l ⊢
      change j < q.1+1 at l
      have a : i < q.1 := by omega
      simp only [pushId,store_other _ _ a.ne]
      by_cases k : j = q.1
      · rw [k,store_same]
        exact ((enumerate_spec f n).valid i a).1
      · rw [store_other _ _ k]
        exact ih (show j < q.1 by omega)
    · rw [ite_eq_right m] at l ⊢
      exact ih l

namespace File

variable (f : File h w e l)
include f

end File

end

end

end Marked

end NR53.Contacts
