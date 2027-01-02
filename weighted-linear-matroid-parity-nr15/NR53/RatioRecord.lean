import NR53.RatioBasis
import NR53.RatioRun

/-! Independent outputs cannot contain two records giving the same result on every zero test. This supplies a well-defined lookup by decoded support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ratio
open Finset
variable {F X V : Type} [Field F] [DecidableEq F] {i j k n d r : ℕ}
    {U : Finset ℕ} {I : Type*} {T : I → ℝ}

variable {E Y : Type} [AddCommGroup E] [Module F E]
    {f : V → Line F} {v : V → E} {l : List V} {x : V}

theorem selected_sub (f : V → Line F) (l : List V) : List.Sublist (basis f l) l :=
  sublist _ _ _

theorem Dual.independent (d : Dual f v l) : Independent F v (basis f l) :=
  Ratio.independent (endpoints_depth f l) (endpoints_cover f l) d

theorem Dual.detect (d : Dual f v l) (β : E →ₗ[F] F)
    (m : x ∈ l) (nz : β (v x) ≠ 0) :
    ∃ y ∈ basis f l, β (v y) ≠ 0 :=
  detects (endpoints_depth f l) (endpoints_cover f l) d β m nz

omit [DecidableEq F]
theorem Independent.ne (d : Independent F v l) (h : x ∈ l) : v x ≠ 0 := by
  obtain ⟨i,rfl⟩ := List.get_of_mem h
  exact LinearIndependent.ne_zero i d

theorem Independent.unique (d : Independent F v l) {y : V} (a : x ∈ l) (b : y ∈ l)
    (eq : ∀ β : E →ₗ[F] F, β (v x) ≠ 0 ↔ β (v y) ≠ 0) : x = y := by
  obtain ⟨i,rfl⟩ := List.get_of_mem a
  obtain ⟨j,rfl⟩ := List.get_of_mem b
  by_cases p : i = j
  · rw [p]
  · apply False.elim
    apply LinearIndependent.notMem_span d i
    apply UMP.Shell.span_iff_detect.mpr
    intro β h
    exact ⟨_,⟨j,Ne.symm p,rfl⟩,(eq β).mp h⟩

def atId [DecidableEq Y] (tag : V → Y) (v : V → E) (l : List V) (y : Y) :=
  ((l.find? (fun x => decide (tag x = y))).map v).getD 0

theorem Independent.references [DecidableEq Y] (d : Independent F v l)
    (tag : V → Y)
    (same : ∀ x ∈ l, ∀ y ∈ l, tag x = tag y →
      ∀ β : E →ₗ[F] F, β (v x) ≠ 0 ↔ β (v y) ≠ 0)
    (h : x ∈ l) :
    atId tag v l (tag x) = v x := by
  unfold atId
  cases q : l.find? (fun u => decide (tag u = tag x)) with
  | none => exact (List.find?_eq_none.mp q x h (decide_eq_true rfl)).elim
  | some y =>
    have e := List.mem_of_find?_eq_some q
    have u := List.find?_some q
    have b : tag y = tag x := of_decide_eq_true u
    rw [d.unique e h (same _ e _ h b)]
    rfl

theorem Independent.mapped (d : Independent F v l) {tag : V → Y} {read : Y → E}
    (h : ∀ x ∈ l, read (tag x) = v x) : Independent F read (l.map tag) := by
  let e := Fin.cast (List.length_map (f := tag) (as := l))
  have u : Function.Injective e := by intro i j a;exact Fin.ext (congrArg (@Fin.val l.length) a)
  have q : (fun i : Fin (l.map tag).length => read ((l.map tag).get i)) =
      (fun i : Fin l.length => v (l.get i)) ∘ e := by
    funext i
    rw [List.get_eq_getElem,List.getElem_map]
    exact h _ (List.getElem_mem _)
  unfold Independent
  rw [q]
  exact LinearIndependent.comp d e u

end NR53.Ratio
