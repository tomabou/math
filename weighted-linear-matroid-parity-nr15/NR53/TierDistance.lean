import NR53.TierRoot

/-! W8 for the two-sided selector construction. A net gain bounds the removals by the insertions. At most two new pairs are inserted per shared group. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type} [Field F]

namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {B : Matrix I I F}
  {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
variable [Fintype I] [DecidableEq I]

variable {y : Answer} {L : ℕ}

def candidates (x : Loom F) (y : Answer) : Finset (Fin x.a) :=
  univ.filter (fun j => y.1 (x.k+j.val))
def literals (x : Loom F) (y : Answer) : Finset (Fin x.c) :=
  univ.filter (fun j => y.1 (x.k+x.a+j.val))
def groups (x : Loom F) (d : Fan I (Fin x.a) (Fin x.h)) (y : Answer) :=
  (x.candidates y).image (fun j => (d.side j).1)
def used (x : Loom F) (d : Fan I (Fin x.a) (Fin x.h)) (y : Answer) :=
  (x.groups d y).disjSum (x.literals y)

omit [Fintype I] [DecidableEq I] in
theorem Index.insertions (o : x.Index d) (y : Answer) :
    (x.set y \ givenPairs x.p x.k).card ≤
      (x.candidates y).card + (x.literals y).card := by
  rw [← card_disjSum]
  apply card_le_card_of_surjOn (fun j : Fin x.a ⊕ Fin x.c =>
    o.number (.inr (.inr j)))
  intro j hj
  obtain ⟨h,j₀⟩ := mem_sdiff.mp hj
  obtain ⟨i,rfl⟩ := o.number.surjective j
  rcases i with i | g | i | i
  · have v := (o.order i).isLt
    exact False.elim (j₀ (given.mpr (by rw [o.row];unfold k;omega)))
  · exact False.elim (j₀ (given.mpr (by rw [o.group];unfold k;omega)))
  · refine ⟨.inl i,inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ i,?_⟩),rfl⟩
    simpa only [member,o.axis] using h
  · refine ⟨.inr i,inr_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ i,?_⟩),rfl⟩
    simpa only [member,o.pure] using h

omit [Fintype I] [DecidableEq I] [Field F] in
theorem group_limit (q : Arraying.allowed d (x.picked y)) :
    (x.candidates y).card ≤ 2 * (x.groups d y).card := by
  have z : (x.candidates y).card ≤ ((x.groups d y) ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn d.side
    · intro i h
      exact mem_product.mpr ⟨mem_image_of_mem _ h,mem_univ _⟩
    · exact fun _ j _ i e => q.1 (mem_filter.mp j).2 (mem_filter.mp i).2 e
  simpa only [card_product,card_univ,Fintype.card_bool,mul_comm] using z

end Loom

end NR53.Rack
