import NR53.InitLabPeriodBadge
import NR53.InitLabPeriodRows
import NR53.FrontTrace

/-! The entry pointer of each large cut uses a single old slot and the global mass. This computation reads no proof-only names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
open scoped Classical
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n}
  {s : Fin n → ℤ} {l : IndexStack F} {H p : ℕ}
  {α : Fin n → Fin p → Prop} {f : Fin n → Prop}
  {A : Tagged F (Fin n) (Fin p)} {v : Inventory F (Fin p) n}

def address (r p : ℕ) (x : Cabinet F) (l : IndexStack F) (a : Tables) (j : ℕ) :
    Recovery.Labels.Name (Recovery.Book F) :=
  ((2*r+1,p),(l.2.1 j ((x.2 j).2.1-a.depths j)).head,l.2.2)

theorem virtual_wide (q : Verified x C root s) (c : Virtual r H x D d j)
    (h : 0 < H) : IndexStack.wide j (cell x d j) := by
  obtain ⟨_,_,w,_⟩ := q.branch c.1.held
  obtain ⟨i,a,b⟩ := w.other
  by_contra g
  have e : Bands.rows (rowBits n r) (cell x d j) ⊆ ({i,j} : Finset (Fin n)) := by
    intro k u
    rw [mem_insert,mem_singleton]
    by_contra! l
    exact g ⟨i,k,a,(Bands.in_rows.mp u).1,b,l.2,l.1.symm⟩
  have v := c.2.trans (card_le_card e)
  rw [card_insert_of_notMem (by simpa using b),card_singleton] at v
  omega

theorem real_address (l : IndexStack F) (q : Verified x C root s) (c : Cut x D d j)
    (size : r ≤ n) :
    address r p x l (tables n r D H x) j.val =
      ((massOf (small n r),p),(l.2.1 j.val (past x d j).2.1).head,l.2.2) := by
  rw [address,massOf,small_card size,past_depth,(q.member_data c c.held r H).1]
  rfl

end NR53.Branched.Rescan.Period
