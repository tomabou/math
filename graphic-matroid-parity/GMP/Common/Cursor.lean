import GMP.Common.Ordinary

/-!
# The boundary index is already stored in the frozen cut table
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
open GMP.Search.Cuts.Family

theorem at_raw : i ∈ h.family.chain k (.raw x) ↔ h.family.keep k i ∧ x ∈ h.members i := by
  rw [mem_chain]
  exact and_congr_right fun _ => ⟨fun p => p.1 (mem_singleton_self x),
    fun m => ⟨singleton_subset_iff.mpr m,by simp⟩⟩

theorem inner_mark (mem : x ∈ h.members J.val) :
    ∃ i, h.family.keep k i ∧ h.exposedHere i x ∧
      (h.family.cursor k (.raw x)).1 = h.CutId i := by
  have ne : (h.family.chain k (.raw x)).Nonempty := ⟨J.val,h.at_raw.mpr ⟨(h.peak J).1,mem⟩⟩
  let i := (h.family.chain k (.raw x)).min' ne
  obtain ⟨hi,mx⟩ := h.at_raw.mp (min'_mem _ ne)
  refine ⟨i,hi,⟨mx,?_⟩,congrArg Prod.fst (cursor_nonempty ne)⟩
  exact fun j child hit => (h.before hi child).not_ge (min'_le _ j
    (h.at_raw.mpr ⟨(h.mem_children.mp child).1,hit⟩))

theorem scan_switch (ok : Valid h L) (scan : h.scanned J j x)
    (high : k < h.level x) :
    ∃ i v, h.Switch x i ∧ (h.code x).1 = some v ∧
      (h.family.cursor k (.raw x)).1 = h.CutId i := by
  obtain ⟨i,hi,m,read⟩ := h.inner_mark scan.1
  have some : (h.code x).1 ≠ none := by
    intro nil
    have eq := h.bundle_self ok hi m scan.2.1
    simp [bundle,nil] at eq
  obtain ⟨v,fst⟩ := Option.ne_none_iff_exists'.mp some
  exact ⟨i,v,⟨scan.2.1,high,hi,m⟩,fst,read⟩

end GMP.Panels.FrozenChart
