import GMP.Graphic.Pivot
import UMP.HIPivotContact
import UMP.HIPivotSparse

/-!
# The binary correction across a new block

A single old contact can disappear as well as appear. We work with its
undirected indicator in the binary field. This allows the correction
formula to be used without choosing a row orientation at call sites.
-/

namespace GMP.Search.Physical

open UMP UMP.HI UMP.Frozen GMP.Graphic

variable {V : Type} {A B : V → V → Bit} {x y b : V} {base : V → Bool} {d : Step2 V}

def bit (A : V → V → Bit) (x y : V) : Bit := if edge A x y then 1 else 0

theorem bit_ne : bit A x y ≠ 0 ↔ Adj A x y := by simp [bit,edge_iff]

theorem bit_eq (e : Adj A x y ↔ Adj B x y) : bit A x y = bit B x y := by
  unfold bit
  have h : edge A x y = edge B x y := Bool.eq_iff_iff.mpr (edge_iff.trans (e.trans edge_iff.symm))
  rw [h]

theorem bit_symm (A : V → V → Bit) (x y : V) : bit A x y = bit A y x := by
  simp only [bit,edge_iff,Adj,or_comm]

theorem zero (e : ¬Adj A x y) : bit A x y = 0 := by simp [bit,edge_iff,e]

private theorem one : ∀ a : Bit, a ≠ 0 → a = 1 := by decide

private theorem row (bi : Bipartite base A) (h : base x = true) : bit A x y = A x y := by
  by_cases e : A x y = 0
  · simp [bit,edge_iff,bi.row h,e]
  · simp [bit,edge_iff,bi.row h,one _ e]

private theorem col (bi : Bipartite base A) (h : base x = false) : bit A x y = A y x := by
  by_cases e : A y x = 0
  · simp [bit,edge_iff,bi.col h,e]
  · simp [bit,edge_iff,bi.col h,one _ e]

variable [DecidableEq V]

theorem same (hx : d.old x) (hy : d.old y) (eq : d.inside x = d.inside y) :
    bit (d.after A) x y = bit A x y := by
  apply bit_eq
  rw [Adj,Adj,Step2.same hx hy eq,Step2.same hy hx eq.symm]

theorem untouched (hx : d.old x) (hy : d.old y) (inside : d.inside x = true)
    (quiet : ¬Adj A x d.c) : bit (d.after A) x y = bit A x y := by
  apply bit_eq
  by_contra h
  rcases Step2.edge_change h with e|e|e|e
  · exact e hx
  · exact e hy
  · exact quiet e.2.2.1
  · exact Bool.noConfusion (inside.symm.trans e.2.1)

/-- When an old inside entrance faces the anchor, its outside row
is toggled by exactly the retiring row. -/
theorem correction (h : d.Valid base A) (inside : d.inside x = true)
    (out : d.inside y = false) (touch : Adj A x d.c) :
    bit (d.after A) x y = bit A x y + bit A d.g y := by
  have hx := h.old_of_adj touch
  have hy := h.outside out
  have diff := h.bip.flip touch
  cases e : d.tipRow with
  | false =>
    have c : base d.c = false := h.side.trans e
    have r : base x = true := by
      cases hr : base x
      · exact (diff (hr.trans c.symm)).elim
      · rfl
    have g : base d.g = true := h.sideG.trans (by simp [e])
    have a := one _ ((h.bip.col c).mp h.arc)
    have b := one _ ((h.bip.row r).mp touch)
    rw [row h.preserved r,row h.bip r,row h.bip g,Step2.old_old hx hy]
    simp [Step2.copy,Insertion.insert,Insertion.copiedColumn,Insertion.copiedRow,e,
      inside,out,a,b,CharTwo.sub_eq_add]
  | true =>
    have c : base d.c = true := h.side.trans e
    have r : base x = false := by
      cases hr : base x
      · rfl
      · exact (diff (hr.trans c.symm)).elim
    have g : base d.g = false := h.sideG.trans (by simp [e])
    have a := one _ ((h.bip.row c).mp h.arc)
    have b := one _ ((h.bip.col r).mp touch)
    rw [col h.preserved r,col h.bip r,col h.bip g,Step2.old_old hy hx]
    simp [Step2.copy,Insertion.insert,Insertion.copiedColumn,Insertion.copiedRow,e,
      inside,out,a,b,CharTwo.sub_eq_add]

theorem inherit_bit (h : d.Valid base A) (out : d.inside y = false) :
    bit (d.after A) d.bud y = bit A d.g y := by
  unfold bit
  have e : edge (d.after A) d.bud y = edge A d.g y := by
    apply Bool.eq_iff_iff.mpr
    rw [edge_iff,edge_iff,h.bud (h.outside out),out,eq_self,true_and]
  rw [e]

end GMP.Search.Physical

