import GMP.Refresh.Probe
import GMP.Panels.KeyStrict
import GMP.Panels.Delta.Support
import GMP.Panels.VectorPolarity

/-!
# Motion of the cut and cycle vectors

Solve the later root system on its complete set of switched names.
Expansion onto the earlier tree automatically suppresses the old
switched coordinates. Invertibility recovers the side of every
contributing original coefficient, hence of every visible label.
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


/-- For an available position under closure rule S, the raw
column has not been offset and still avoids the switched names. -/
structure AtRest (D : h.Bag) (c : h.Terminal) : Prop where
  free : D.Unused c
  offset : D.offset c = 0
  avoids : ∀ x, h.stencil c x ≠ 0 → x ∉ D.U

theorem major_support (p : D.Here C) (nz : h.majorPart C x ≠ 0) : x ∈ D.U := by
  rw [majorPart,ite_ne_right_iff] at nz
  exact (D.W_iff.mp (p _ nz.2)).resolve_right (fun a => h.major_dummy a nz.1)

theorem restriction_zero (run : Change.Lineage G.matrix s t h.code)
    (f : D.AtRest c) (sol : D.Solves c C) (mx : x ∈ D.U) :
    (h.K0 *ᵥ (h.stencil c + h.majorPart C)) x = 0 := by
  let y : ↥D.U := ⟨x,mx⟩
  have e := congrFun (D.solve_K run f.free sol) y
  rw [D.probes,GMP.Refresh.probe,Pi.add_apply,f.offset] at e
  have l : (h.K0 *ᵥ h.majorPart C) x = (D.K *ᵥ fun j : ↥D.U => C j.val) y := by
    rw [Matrix.mulVec,Matrix.mulVec,dotProduct_comm,dotProduct_comm (D.K y)]
    exact D.original_sum sol.here (h.K0 x)
  rw [Matrix.mulVec_add,Pi.add_apply,l,e]
  change (h.K0 *ᵥ h.stencil c) x + ((h.K0 *ᵥ h.stencil c) x + 0) = 0
  rw [add_zero,CharTwo.add_self_eq_zero]

noncomputable def residueAt (B : h.Bag) (C : SignalSpace n m) :=
  GMP.Refresh.mix B.U (h.majorPart C) 0

theorem aligned_signal (B : h.Bag) (E : SignalSpace n m) (off : ∀ x ∈ B.U, (h.K0 *ᵥ E) x = 0) :
    GMP.Refresh.mix B.U E 0 + B.current *ᵥ GMP.Refresh.mix B.U E 0 =
      E + h.K0 *ᵥ E := by
  have e : GMP.Refresh.mix B.U E 0 = GMP.Refresh.mix B.U E (h.K0 *ᵥ E) := by
    funext x
    by_cases hit : x ∈ B.U
    · simp only [GMP.Refresh.mix,ite_eq_left hit,off x hit,Pi.zero_apply]
    simp only [GMP.Refresh.mix,ite_eq_right hit]
  rw [e,B.pivot]
  funext x
  simp only [Pi.add_apply,GMP.Refresh.mix]
  split
  · exact add_comm _ _
  rfl
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem change_signal (run : Change.Lineage G.matrix s t h.code)
    (sub : B.U ⊆ D.U) (f : D.AtRest c) (sol : D.Solves c C) :
    h.stencil c + B.residueAt C + B.current *ᵥ (h.stencil c + B.residueAt C) =
      (h.stencil c + h.majorPart C) + h.K0 *ᵥ (h.stencil c + h.majorPart C) := by
  have cover : h.stencil c + B.residueAt C =
      GMP.Refresh.mix B.U (h.stencil c + h.majorPart C) 0 := by
    funext x
    by_cases hit : x ∈ B.U
    · have zero : h.stencil c x = 0 :=
        not_not.mp (fun nz => f.avoids _ nz (sub hit))
      simp only [Pi.add_apply,residueAt,GMP.Refresh.mix,ite_eq_left hit,zero,zero_add]
    simp only [Pi.add_apply,residueAt,GMP.Refresh.mix,ite_eq_right hit]
  rw [cover]
  exact aligned_signal B _ (fun _ mx => restriction_zero run f sol (sub mx))

theorem residue_self (p : D.Here C) : D.residueAt C = 0 := by
  funext x
  rw [residueAt,GMP.Refresh.mix]
  split
  · rfl
  next off => exact not_not.mp (mt (major_support p) off)

/-- Projecting from the later tree onto the old tree removes precisely
the terms of the root inverse on names switched at the earlier date. -/
theorem transfer_signal (run : Change.Lineage G.matrix s t h.code)
    (sub : B.U ⊆ D.U) (f : D.AtRest c) (sol : D.Solves c C) :
    h.stencil c + B.residueAt C + B.current *ᵥ (h.stencil c + B.residueAt C) =
      h.stencil c + D.current *ᵥ h.stencil c := by
  have full := change_signal run (Finset.Subset.refl D.U) f sol
  rw [residue_self sol.here,add_zero] at full
  exact (change_signal run sub f sol).trans full.symm

theorem distribution (run : Change.Lineage G.matrix s t h.code)
    (p : D.Here C) (kill : h.Killed C) (B : h.Bag) (x : Node n m) (off : x ∉ B.U) :
    B.residueAt C x = ∑ z, C z * glyph (h.code z) x := by
  rw [residueAt,GMP.Refresh.mix,ite_eq_right off]
  exact (h.concentrate run (D.carrier p) kill x).symm
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


/-- Still usable before the pivot. For a maximal shell, using even
one of its pairs retires every unused name of the same block. -/
def FreshAt (B : h.Bag) (x : Node n m) :=
  x ∉ B.U ∧ ∀ J : h.Peak, t.block x = h.bud J.val → B.count (.inl J) = 0

theorem hits_peak (mx : x ∈ B.U) (atJ : t.block x = h.bud J.val) :
    0 < B.count (.inl J) := by
  obtain ⟨i,mi,b,eq⟩ := h.original_iff.mp ((B.local_iff mx J).mpr atJ)
  rw [B.count_at]
  exact card_pos.mpr ⟨i,Delta.in_part.mpr
    ⟨(mem_inter.mp mi).1,(h.group_peak J).mpr (mem_inter.mp mi).2⟩⟩

theorem alone_peak (empty : B.count (.inl J) = 0) (atJ : t.block x = h.bud J.val) :
    B.FreshAt x := by
  refine ⟨fun m => empty.not_gt (hits_peak m atJ),?_⟩
  intro K e
  obtain rfl : K = J := Subtype.ext (h.same_top (h.peak K) (h.peak J) (e.symm.trans atJ))
  exact empty

variable (Y : (B.view false).Day Z)

theorem days_grow : B.proposal ⊆ (B.next Y).proposal := by
  intro i mi
  have le : B.count (h.group i) ≤ (B.next Y).count (h.group i) :=
    B.count_mono Y.relabel.1 _
  exact (Delta.no_change Y (le.eq_or_lt.resolve_right (fun r =>
    Delta.vacant_before Y r mi))).mp mi

theorem switched_grow : B.U ⊆ (B.next Y).U := by
  intro x mx
  rcases mem_union.mp mx with l|r
  · obtain ⟨i,hi,b,rfl⟩ := h.original_iff.mp l
    exact mem_union_left _ (h.original_iff.mpr ⟨_,days_grow Y hi,b,rfl⟩)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp r
  exact mem_union_right _ (mem_image.mpr ⟨_,B.spent_mono Y.relabel.1 hi,rfl⟩)

theorem switched_fresh (mx : x ∈ (B.next Y).U) (off : x ∉ B.U) : B.FreshAt x := by
  refine ⟨off,?_⟩
  intro J atJ
  obtain ⟨i,mi,b,rfl⟩ := h.original_iff.mp (((B.next Y).local_iff mx J).mpr atJ)
  obtain ⟨next,localJ⟩ := mem_inter.mp mi
  have eq := (h.group_peak J).mpr localJ
  have no : i ∉ B.proposal :=
    fun m => off (mem_union_left _ (h.original_iff.mpr ⟨_,m,b,rfl⟩))
  have le : B.count (h.group i) ≤ (B.next Y).count (h.group i) :=
    B.count_mono Y.relabel.1 _
  have rise := le.eq_or_lt.resolve_left (fun eq => no ((Delta.no_change Y eq).mpr next))
  rw [eq] at rise
  obtain ⟨p,atp⟩ := (Delta.rose Y _).mpr rise
  exact Nat.eq_zero_of_not_pos (fun used => ((B.authorized_day Y p).2 J atp).1 ⟨used,.inl rfl⟩)
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem side_major (run : Change.Lineage G.matrix s t h.code)
    (free : D.Unused c) (sol : D.Solves c C) (mx : x ∈ D.U) (nz : C x ≠ 0) :
    (config G.matrix s).base x = h.polarity c := by
  let f : ↥D.U → Bit :=
    fun i => if (config G.matrix s).base i.val = h.polarity c then C i.val else 0
  have orig := D.solve_K run free sol
  have eq : D.K *ᵥ f = D.vector c := by
    funext i
    by_cases hi : (config G.matrix s).base i.val = h.polarity c
    · rw [show D.vector c i = 0 from not_not.mp (fun h => D.vector_side run h hi)]
      refine sum_eq_zero ?_
      intro j _
      by_cases a : (config G.matrix s).base j.val = h.polarity c
      · exact mul_eq_zero_of_left (not_not.mp (fun z => h.K0_side z (hi.trans a.symm))) _
      simp only [f,ite_eq_right a,mul_zero]
    rw [← orig]
    refine sum_congr rfl ?_
    intro j _
    by_cases a : (config G.matrix s).base j.val = h.polarity c
    · simp only [f,ite_eq_left a]
    have t : (config G.matrix s).base i.val = (config G.matrix s).base j.val := by
      cases b : h.polarity c <;> rw [b] at a hi <;> simp at a hi <;> exact hi.trans a.symm
    have zero : D.K i j = 0 := not_not.mp (fun w => h.K0_side w t)
    exact (mul_eq_zero_of_left zero _).trans (mul_eq_zero_of_left zero _).symm
  have same : f = fun i : ↥D.U => C i.val :=
    Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det D.K).mpr (isUnit_iff_ne_zero.mpr D.regular_K)) (eq.trans orig.symm)
  by_contra diff
  have h := congrFun same ⟨x,mx⟩
  exact nz (h.symm.trans (ite_eq_right diff))

theorem side_visible (run : Change.Lineage G.matrix s t h.code)
    (free : D.Unused c) (sol : D.Solves c C) (nz : C x ≠ 0) (shown : glyph (h.code x) ≠ 0) :
    (config G.matrix s).base x = h.polarity c := by
  have nz' := nz
  rw [D.expand run sol.here (D.killed sol) shown] at nz'
  obtain ⟨i,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz'
  exact (h.path_side run (right_ne_zero_of_mul hit)).trans
    (side_major run free sol i.property (left_ne_zero_of_mul hit))
end GMP.Panels.FrozenChart.Bag
