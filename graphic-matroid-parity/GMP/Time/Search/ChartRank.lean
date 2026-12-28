import GMP.Time.Search.Names
import GMP.Time.Search.Intervals
import GMP.Time.Search.Code

/-!
# Reading the padded HI chart from the graphic representation

No entry of the reference fundamental matrix is supplied as input.
A record of the graphic chart describes either an interval or two ranks.
Zero and unused names have a blank record.
-/

namespace GMP.Search.Intervals

open UMP UMP.Cover UMP.Augment UMP.Dictionary UMP.HI UMP.HI.Reverse GMP.Graphic
open Ordered.Input Names

def entry (x y : Tree.Row) : Bit :=
  if x.1 then (if y.1 then 0 else test x.2 y.2.1 y.2.2) else 0

def symmetric (x y : Tree.Row) := entry x y + entry y x

@[simp] theorem entry_blank (x : Tree.Row) : entry x Tree.blank = 0 := by
  simp [entry,Tree.blank,test]

@[simp] theorem blank_entry (x : Tree.Row) : entry Tree.blank x = 0 := by rfl

@[simp] theorem symmetric_blank (x : Tree.Row) : symmetric x Tree.blank = 0 := by simp [symmetric]
@[simp] theorem blank_symmetric (x : Tree.Row) : symmetric Tree.blank x = 0 := by simp [symmetric]

theorem nz_iff_bool (x y : Tree.Row) :
    symmetric x y ≠ 0 ↔ entry x y ≠ 0 ∨ entry y x ≠ 0 := by
  unfold symmetric entry
  cases x.1 <;> cases y.1 <;> simp

variable {n m : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {a : Array Tree.Row} (T : Tree.Chart G s a) (hs : Independent G.matrix s)

include T in
theorem unused (i : Fin (2*m+n+1)) (b : Bool) : Tree.row a (aux n m i.val b) = Tree.blank :=
  T.aux _ (by unfold aux; omega)

include T hs in
theorem chart_read (x y : Node n m) :
    chartAt G.matrix s (2*m+n) x y = entry (Tree.row a (num x)) (Tree.row a (num y)) := by
  obtain ⟨h,eq⟩ := Certified.table_spec hs
  rw [chartAt,eq]
  rcases y with ⟨j,d⟩|w|⟨i,b⟩
  · by_cases inSet : j ∈ s
    · rw [num,T.selected _ (Instance.mem_positions.mpr inSet)]
      rcases x with ⟨i,b⟩|v|v
      · by_cases e : i ∈ s <;> simp [fill,e,inSet,entry]
      · by_cases e : v ∈ Blocks.active G.matrix s <;> simp [fill,e,inSet,entry]
      · simp [fill,entry]
    have miss : (j,d) ∉ Instance.positions s := mt Instance.mem_positions.mp inSet
    rw [num,T.other _ miss]
    rcases x with ⟨i,b⟩|v|⟨i,b⟩
    · by_cases e : i ∈ s
      · rw [num,T.selected _ (Instance.mem_positions.mpr e)]
        simp only [fill,dite_eq_left e,ite_eq_right inSet,fundamental_eq T hs h]
        rfl
      · have ne : (i,b) ∉ Instance.positions s := mt Instance.mem_positions.mp e
        rw [num,T.other _ ne]
        simp [fill,e,entry]
    · by_cases e : v ∈ Blocks.active G.matrix s
      · rw [num,T.root v ((Roots.chart_active T hs v).mp e)]
        simp only [fill,dite_eq_left e,ite_eq_right inSet,fundamental_eq T hs h]
        rfl
      · rw [num,T.inactive _ (mt (Roots.chart_active T hs v).mpr e)]
        simp [fill,e]
    · rw [num,unused T]
      simp [fill]
  · by_cases e : T.c w = w
    · rw [num,T.root _ e]
      rcases x with _|_|_ <;> simp [fill,entry]
    · rw [num,T.inactive _ e,entry_blank]
      rcases x with _|_|_ <;> rfl
  · rw [num,unused T,entry_blank]
    rcases x with _|_|_ <;> rfl

include T hs in
theorem chart_bit (x y : Node n m) :
    Physical.bit (chartAt G.matrix s (2*m+n)) x y = symmetric (Tree.row a (num x)) (Tree.row a (num y)) := by
  have e : Physical.bit (chartAt G.matrix s (2*m+n)) x y ≠ 0 ↔
      symmetric (Tree.row a (num x)) (Tree.row a (num y)) ≠ 0 := by
    rw [Physical.bit_ne,nz_iff_bool,Adj,chart_read T hs,chart_read T hs]
  exact (by decide : ∀ u v : Bit, (u ≠ 0 ↔ v ≠ 0) → u = v) _ _ e

end GMP.Search.Intervals

