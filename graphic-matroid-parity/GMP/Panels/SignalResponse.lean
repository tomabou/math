import GMP.Panels.SignalLine

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

abbrev Plate := Matrix h.Terminal h.Terminal Bit

def response (h : FrozenChart G s t k a) (A : h.Plate) :=
  ∀ c g j, ∃ f : SignalSpace n m →ₗ[Bit] Bit,
    (∀ C, A c (h.outlet g j C) = A c (h.outlet g j 0) + f C) ∧
    (∀ x, t.Sealed x → f (atom x) = 0)

structure Reduced (h : FrozenChart G s t k a) (A : h.Plate) : Prop where
  symmetric : ∀ x y, A x y = A y x
  grades : ∀ x y, A x y ≠ 0 → h.age x + h.age y = 2*k+1
  empty : ∀ y, A none y = 0
  line : h.response A

variable {I : Type} [Fintype I] [DecidableEq I] {P : I → h.Terminal}

theorem basis_reduced : h.Reduced h.plate :=
  ⟨h.swap_contact,h.contact_grade,h.contact_zero,
    fun c g j => ⟨h.ripple c g j,h.plate_out c g j,fun _ => h.ripple_sealed c g j⟩⟩

open Residue

theorem reduction (reg : (h.plate.submatrix P P).det ≠ 0) :
    h.Reduced (after h.plate P) := by
  refine ⟨commuting reg h.swap_contact,Residue.complementary reg h.contact_grade,
    fun y => (unused (fun _ => h.contact_zero _) y).trans (h.contact_zero _),?_⟩
  intro c g j
  let f := h.ripple c g j - ∑ i, left h.plate P c i • h.ripple (P i) g j
  refine ⟨f,?_,?_⟩
  · intro C
    simp only [f,after_apply,h.plate_out _ _ _ C,LinearMap.sub_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,smul_eq_mul,mul_add,sum_add_distrib]
    ring
  intro x sealed
  simp only [f,LinearMap.sub_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    h.ripple_sealed _ _ _ sealed,smul_zero,sum_const_zero,sub_zero]

theorem after_singleton {A : h.Plate} (r : h.Reduced A) (x : h.Terminal) : A x x = 0 := by
  by_contra ne
  have c := r.grades _ _ ne
  omega

end GMP.Panels.FrozenChart
