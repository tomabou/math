import GMP.Panels.Decoder.Choices
import GMP.Structures.Generate

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


def Encodes (arr : Array A) (g : Fin p → A) :=
  arr.size = p ∧ ∀ i : Fin p, arr[i.val]? = some (g i)

theorem indexed {r : Generator E A} {g : Fin p → A} {e : E} {k : ℕ}
    (init : A)
    (steps : ∀ i : Fin p, (r (e,i.val)).1 = (e,g i) ∧ (r (e,i.val)).2 ≤ k) :
    let z := fill r init (p,e)
    z.1.1 = e ∧ Encodes z.1.2 g ∧ z.2 ≤ 3+p*(k+7) := by
  let pad (i : ℕ) := if h : i < p then g ⟨i,h⟩ else init
  have call : Calls r e p pad k := by
    intro i h
    simpa [pad,h] using steps ⟨i,h⟩
  obtain ⟨back,out,cost⟩ := call.spec init
  refine ⟨back,⟨out.1,fun i => ?_⟩,cost⟩
  simpa [pad,i.isLt] using out.2 _ i.isLt

def part (u : Fin p → Bit) (i : ℕ) := ∑ j ∈ univ.filter (fun j : Fin p => j.val < i), u j

theorem part_zero (u : Fin p → Bit) : part u 0 = 0 := by simp [part]

theorem part_last (u : Fin p → Bit) : part u p = ∑ j, u j := by simp [part]

theorem part_next (u : Fin p → Bit) (i : Fin p) :
    part u (i.val+1) = part u i.val + u i := by
  have h : univ.filter (fun j : Fin p => j.val < i.val+1) =
      insert i (univ.filter (fun j : Fin p => j.val < i.val)) := by
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  rw [part,h,sum_insert (by simp),part,add_comm]

end GMP.Panels.Decoder

