import GMP.Common.Cursor
import GMP.Recover.Correction

/-!
# Recovering the exact inverse change of basis from two tables
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix

variable {C E : SignalSpace n m}
  {V : Node n m → SignalSpace n m} {J K : h.Peak} {p : h.Loose} {g : h.Group}

open GMP.Trail GMP.Search.Names
variable {L : Library} {a₁ b₁ : Node n m} {r w : Row n m} {d : ℕ}

open Commit


theorem inner_at (ok : Valid h L) (x : Node n m) :
    innermost (L,num x) = (h.family.cursor k (.raw x)).1 := by
  rw [innermost,ok.source]
  have eq := (h.charts_ready.raw_info (GMP.Search.Names.bound x)).1
  change _ = (Frozen.getRow a.cuts (num x)).smallest at eq
  rw [h.recorded.raw] at eq
  exact eq

theorem jump (ok : Valid h L) (sc : h.scanned J j x) (gt : k < h.level x) :
    (correction (L,num x) = 0 ∧ atom x = h.unitBasis x) ∨
    ∃ y, correction (L,num x) = num y ∧ h.Together x y ∧
      atom x = h.unitBasis x + h.unitBasis y := by
  obtain ⟨i,v,hx,first,atX⟩ := h.scan_switch ok sc gt
  obtain ⟨_,_,hi,here⟩ := hx
  have hx : h.Switch x i := ⟨sc.2.1,gt,hi,here⟩
  have forest := h.codeForest ok.lineage
  rw [h.switched ok hx,h.bundle_eq first]
  simp only [correction,ok.codes,Probe.encode,h.inner_at ok,atX]
  cases tail : (h.code x).2 with
  | none =>
    simp only [Probe.symbol,Option.map_none,Option.getD_none,ok.sentinel,ite_self]
    exact .inl ⟨trivial,by rw [h.end_label ok.lineage sc.2.1 (Prod.ext first tail),
      h.restrict_atom here.1]⟩
  | some w =>
    have live := (forest.paired tail).1
    obtain ⟨y,head⟩ := forest.complete w live
    rw [h.step_label ok.lineage sc.2.1 (Prod.ext first tail),h.restrict_plus,
      h.restrict_atom here.1]
    simp only [Probe.symbol,Option.map_some,Option.getD_some,ok.isIn_iff hi head,ok.label head]
    by_cases mem : y ∈ h.members i
    · obtain ⟨there,lv⟩ := h.continues_inside ok.lineage hi here tail head mem
      have sy := h.direct_listed ok.lineage hi.1 mem (Option.ne_none_iff_exists'.mpr ⟨w,head⟩)
      have hy : h.Switch y i := ⟨sy,lv.symm ▸ gt,hi,there⟩
      refine .inr ⟨y,ite_eq_left mem,h.same_region hi here there lv sc.2.1 sy,?_⟩
      rw [h.switched ok hy,h.bundle_eq head]
      funext z
      simp only [Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    exact .inl ⟨ite_eq_right mem,by rw [h.clipped_outside ok hi mem head live,add_zero]⟩

end GMP.Panels.FrozenChart

