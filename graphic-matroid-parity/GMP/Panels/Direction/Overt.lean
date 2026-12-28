import GMP.Panels.Direction.Palette
import GMP.Panels.Direction.Spectrum
import GMP.Stable.Silent

/-!
# Only newly used blocks can contribute

Suppress the entire original expansion of a previously used
maximal shell, and the retired coordinates of exterior pairs and
sources. The restricted coefficient identity gives a sum of
nonzero labels in the newly used blocks.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem dummy_in_peak (aux : OnDummy t x) : ∃ J : h.Peak, t.block x = h.bud J.val := by
  obtain ⟨e,me,part⟩ := aux
  obtain ⟨K,c,l,_⟩ := h.guarded.attached _ me
  obtain ⟨i,hi,sub⟩ := h.raw_outer c
  have top := ((h.mem_top hi).mp (sub l)).1
  refine ⟨⟨i,h.peak_iff.mpr hi⟩,?_⟩
  rcases part with rfl|rfl
  · exact top
  exact ((h.tips e me).2.1 _ (h.walls.own _ me)).symm.trans top

theorem partition_label (mx : x ∈ D.W) :
    (∃ J : h.Peak, t.block x = h.bud J.val) ∨ h.major x ∧ h.ExteriorPosition x := by
  by_cases yes : ∃ J : h.Peak, t.block x = h.bud J.val
  · exact .inl yes
  have m := (D.W_iff.mp mx).resolve_right (fun a => yes (dummy_in_peak a))
  refine .inr ⟨D.U_major m,?_⟩
  intro i hi mem
  exact yes ⟨⟨i,h.peak_iff.mpr hi⟩,((h.mem_top hi).mp mem).1⟩

theorem fresh_glyph (lib : Valid h L) (mx : x ∈ D.W) (hit : glyph (h.code x) y ≠ 0) :
    B.FreshAt x ↔ B.FreshAt y := by
  rcases partition_label mx with ⟨J,e⟩ | ⟨major,ext⟩
  · have f := (h.glyph_block lib (glyph_uses hit)).symm.trans e
    exact ⟨fun l => alone_peak (l.2 J e) f,fun l => alone_peak (l.2 J f) e⟩
  rw [h.unaltered lib.lineage major ext] at hit
  obtain rfl : x = y := by simpa [atom] using hit
  rfl

noncomputable def surplus (B : h.Bag) (C : SignalSpace n m) (x : Node n m) :=
  if B.FreshAt x then C x else 0

theorem surplus_coeff (lib : Valid h L) (p : D.Here C) (kill : h.Killed C) (B : h.Bag)
    (y : Node n m) :
    h.coefficients (B.surplus C) y = if B.FreshAt y then h.majorPart C y else 0 := by
  rw [← h.concentrate lib.lineage (D.carrier p) kill]
  by_cases live : B.FreshAt y
  · rw [ite_eq_left live]
    refine sum_congr rfl ?_
    intro x _
    by_cases a : C x * glyph (h.code x) y = 0
    · rw [a,surplus]
      split
      · exact a
      rw [zero_mul]
    rw [surplus,ite_eq_left ((fresh_glyph lib (p _ (left_ne_zero_of_mul a))
      (right_ne_zero_of_mul a)).mpr live)]
  rw [ite_eq_right live]
  apply sum_eq_zero
  intro x _
  by_contra nz
  have left := left_ne_zero_of_mul nz
  rw [surplus,ite_ne_right_iff] at left
  exact live ((fresh_glyph lib (p _ left.2) (right_ne_zero_of_mul nz)).mp left.1)
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


/-- A finite sum over the binary field, with a property on each summand. -/
inductive Combination (P : SignalSpace n m → Prop) : SignalSpace n m → Prop
  | zero : Combination P 0
  | term {u : SignalSpace n m} : P u → Combination P u
  | plus {u v : SignalSpace n m} : Combination P u → Combination P v → Combination P (u+v)

theorem Combination.map {P Q : SignalSpace n m → Prop} (p : Combination P C)
    (f : ∀ e, P e → Q e) : Combination Q C := by
  induction p with
  | zero => exact .zero
  | term u => exact .term (f _ u)
  | plus _ _ l r => exact .plus l r

/-- The root inverse only needs nonzero terms on the correct side
and at levels no higher than the moving position. -/
structure Deposited (B D : h.Bag) (c : h.Terminal) (x : Node n m) : Prop where
  here : x ∈ D.W
  active : ∃ y ∈ D.U, t.block x = t.block y
  live : B.FreshAt x
  side : (config G.matrix s).base x = h.polarity c
  small : h.level x ≤ h.age c
  shown : glyph (h.code x) ≠ 0

theorem combine_surplus (lib : Valid h L) (free : D.Unused c) (sol : D.Solves c C)
    (B : h.Bag) : Combination (fun E => ∃ x, B.Deposited D c x ∧ E = glyph (h.code x))
      (h.coefficients (B.surplus C)) := by
  let f (x : Node n m) : SignalSpace n m := fun y => B.surplus C x * glyph (h.code x) y
  have eqn : h.coefficients (B.surplus C) = ∑ x, f x := by
    funext y
    rw [Finset.sum_apply]
    rfl
  rw [eqn]
  refine sum_induction f _ (fun _ _ l r => .plus l r) .zero ?_
  intro x _
  by_cases zero : B.surplus C x = 0
  · rw [show f x = 0 from funext fun _ => mul_eq_zero_of_left zero _]
    exact .zero
  by_cases hidden : glyph (h.code x) = 0
  · rw [show f x = 0 from funext fun y =>
      mul_eq_zero_of_right _ (congrFun hidden y)]
    exact .zero
  have one : B.surplus C x = 1 := Direction.bit_support _ _ (iff_of_true zero one_ne_zero)
  change B.surplus C x ≠ 0 at zero
  rw [surplus,ite_ne_right_iff] at zero
  have useful : ∃ y ∈ D.U, t.block x = t.block y := by
    have coef := zero.2
    rw [D.expand lib.lineage sol.here (D.killed sol) hidden] at coef
    obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero coef
    exact ⟨_,y.property,h.mark_block lib.lineage (D.U_major y.property)
      (right_ne_zero_of_mul hit)⟩
  exact .term ⟨x,⟨sol.here _ zero.2,useful,zero.1,side_visible lib.lineage free sol zero.2 hidden,
    D.solution_level sol zero.2,hidden⟩,funext (fun y => by simp only [f,one,one_mul])⟩

theorem surplus_residue (lib : Valid h L) (sol : D.Solves c C)
    (fresh : ∀ x ∈ D.U, x ∉ B.U → B.FreshAt x) :
    h.coefficients (B.surplus C) = B.residueAt C := by
  funext x
  rw [surplus_coeff lib sol.here (D.killed sol),residueAt,GMP.Refresh.mix]
  by_cases m : x ∈ B.U
  · rw [ite_eq_left m,ite_eq_right (fun l => l.1 m)]
    rfl
  rw [ite_eq_right m]
  split
  · rfl
  next off => exact (not_not.mp (fun z => off (fresh x (major_support sol.here z) m))).symm
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem transfer (lib : Valid h L) (sub : B.U ⊆ D.U)
    (fresh : ∀ x ∈ D.U, x ∉ B.U → B.FreshAt x) (f : D.AtRest c) :
    ∃ C, Combination (fun E => ∃ x, B.Deposited D c x ∧ E = glyph (h.code x)) C ∧
      h.stencil c + C + B.current *ᵥ (h.stencil c + C) =
        h.stencil c + D.current *ᵥ h.stencil c := by
  obtain ⟨C,sol⟩ := D.solution c
  refine ⟨B.residueAt C,?_,transfer_signal lib.lineage sub f sol⟩
  rw [← surplus_residue lib sol fresh]
  exact combine_surplus lib f.free sol B

theorem transfer_day (lib : Valid h L) (Y : (B.view false).Day Z)
    (f : (B.next Y).AtRest c) :
    ∃ C, Combination (fun E => ∃ x, B.Deposited (B.next Y) c x ∧ E = glyph (h.code x)) C ∧
      h.stencil c + C + B.current *ᵥ (h.stencil c + C) =
        h.stencil c + (B.next Y).current *ᵥ h.stencil c :=
  transfer lib (switched_grow Y) (fun _ => switched_fresh Y) f

theorem empty_U (h : FrozenChart G s t k a) : h.emptyBag.U = ∅ := by
  simp only [Bag.U,h.empty_proposal,h.empty_spent,original,singles,
    image_empty,union_empty]

theorem transfer_base (lib : Valid h L) (f : D.AtRest c) :
    ∃ C, Combination (fun E => ∃ x, h.emptyBag.Deposited D c x ∧ E = glyph (h.code x)) C ∧
      h.stencil c + C + h.K0 *ᵥ (h.stencil c + C) =
        h.stencil c + D.current *ᵥ h.stencil c := by
  obtain ⟨C,sol⟩ := D.solution c
  have full := change_signal lib.lineage (Finset.Subset.refl D.U) f sol
  rw [residue_self sol.here,add_zero] at full
  refine ⟨h.majorPart C,?_,full.symm⟩
  have aux : h.coefficients (h.emptyBag.surplus C) = h.majorPart C := by
    funext x
    rw [surplus_coeff lib sol.here (D.killed sol),ite_eq_left]
    exact ⟨by rw [empty_U]; exact notMem_empty _,fun _ _ => h.empty_count _⟩
  rw [← aux]
  exact combine_surplus lib f.free sol h.emptyBag
end GMP.Panels.FrozenChart.Bag
