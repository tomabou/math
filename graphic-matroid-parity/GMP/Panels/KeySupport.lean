import GMP.Panels.HarmonicRecover
import GMP.Panels.VectorSupport

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)


noncomputable def W := (h.support B.spent B.proposal).vertices

def Here (C : SignalSpace n m) := ∀ x, C x ≠ 0 → x ∈ B.W

theorem W_iff : x ∈ B.W ↔ x ∈ B.U ∨ OnDummy t x := by
  simp only [W,support,U,h.surface_eq,mem_union,mem_biUnion,mem_insert,mem_singleton,OnDummy]
  exact or_right_comm

theorem U_major (mx : x ∈ B.U) : h.major x := by
  rcases mem_union.mp mx with p|z
  · obtain ⟨i,_,b,rfl⟩ := h.original_iff.mp p
    trivial
  obtain ⟨j,_,rfl⟩ := mem_image.mp z
  trivial

theorem U_sub : B.U ⊆ B.W := fun _ mx => B.W_iff.mpr (.inl mx)

theorem carrier (here : B.Here C) : h.Carrier C :=
  fun _ nz => (B.W_iff.mp (here _ nz)).imp_left (fun m => B.U_major m)

theorem original_sum (here : B.Here C) (E : SignalSpace n m) :
    ∑ i, h.majorPart C i * E i = ∑ i : ↥B.U, C i.val * E i.val := by
  rw [← sum_subtype B.U (fun _ => Iff.rfl) (fun x => C x * E x)]
  calc
    _ = ∑ i ∈ B.U, h.majorPart C i * E i := by
      symm
      apply sum_subset (subset_univ _)
      intro x _ off
      apply mul_eq_zero_of_left
      unfold majorPart
      split
      · next valid =>
        by_contra nz
        exact h.major_dummy ((B.W_iff.mp (here x nz)).resolve_left off) valid
      rfl
    _ = _ :=  sum_congr rfl fun i mi => by simp [majorPart,B.U_major mi]

theorem expand (run : Change.Lineage G.matrix s t h.code) (here : B.Here C)
    (kill : h.Killed C) (nz : glyph (h.code x) ≠ 0) :
    C x = ∑ i : ↥B.U, C i.val * h.pathMark i.val x :=
  (h.recover run (B.carrier here) kill nz).trans (B.original_sum here fun i => h.pathMark i x)


end Bag
end GMP.Panels.FrozenChart
