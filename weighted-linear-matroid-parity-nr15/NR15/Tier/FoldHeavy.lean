import NR15.Tier.FoldSelect
/-! Locate the unique child of the same logarithmic size. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def marked (w : Book F) (v : Mem ℕ) (q r : ℕ) :=
  decide (firstAt w.2 r = lastAt w.2 q + 1) &&
  inFoot w q (headAt w.2 r) && decide (v q = v r)

theorem marked_iff (p : Level.Sound n x) (q r : Slot x) :
    marked (book x) (levels (book x)) q.val r.val = true ↔ Heavy p q r := by
  simp only [marked,Bool.and_eq_true,decide_eq_true_eq,levels_eq p]
  change ((top r = bot q+1 ∧ inFoot (book x) q.val (hub p r).val = true) ∧
    lev p q = lev p r) ↔ _
  rw [foot_iff (p:=p)]
  refine and_congr_left fun _ => ⟨?_, fun c => ⟨c.1,c.2 (home p r)⟩⟩
  rintro ⟨h,m⟩
  have a := in_body.mp (home p r)
  rw [h] at a
  exact (child_of m a h.le (h.symm.trans_le (depth p r))).1

def number (v : Ids) := if v.1 = 0 then 0 else v.2 0+1

def strong (w : Book F) (v : Mem ℕ) (q : ℕ) :=
  number (NR53.enumerate (marked w v q) w.2.1)

def heavyAt (w : Book F) (v : Mem ℕ) := tab 0 w.2.1 (strong w v)
def spine (w : Book F) := heavyAt w (levels w)

theorem hit (h : Heavy p q r) : spine (book x) q.val = r.val + 1 := by
  let v := NR53.enumerate (marked (book x) (levels (book x)) q.val) (Level.directory x).1
  have a : NR53.Lists (marked (book x) (levels (book x)) q.val) (Level.directory x).1 v :=
    enumerate_spec _ _
  obtain ⟨i,m,e⟩ := a.all _ r.isLt ((marked_iff p q r).mpr h)
  obtain ⟨l,b⟩ := a.valid 0 (by omega)
  let s : Slot x := ⟨_,l⟩
  have u : s = r := heavy_unique ((marked_iff p q s).mp b) h
  rw [spine,heavyAt,tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  change number v = _
  rw [number,ite_eq_right (by omega : v.1 ≠ 0)]
  exact congrArg Nat.succ (congrArg Fin.val u)

theorem no_hit (h : ¬∃ r, Heavy p q r) : spine (book x) q.val = 0 := by
  let v := NR53.enumerate (marked (book x) (levels (book x)) q.val) (Level.directory x).1
  have a : NR53.Lists (marked (book x) (levels (book x)) q.val) (Level.directory x).1 v :=
    enumerate_spec _ _
  have m : v.1 = 0 := by
    by_contra! y
    obtain ⟨l,b⟩ := a.valid 0 (by omega)
    exact h ⟨⟨_,l⟩,(marked_iff p q _).mp b⟩
  rw [spine,heavyAt,tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  change number v = _
  rw [number,ite_eq_left m]

theorem heavy_iff (p : Level.Sound n x) (q r : Slot x) :
    spine (book x) q.val = r.val + 1 ↔ Heavy p q r := by
  refine ⟨fun h => ?_,hit⟩
  by_cases y : ∃ u, Heavy p q u
  · obtain ⟨u,w⟩ := y
    obtain rfl : u = r := Fin.ext (Nat.succ.inj ((hit w).symm.trans h))
    exact w
  exact (Nat.succ_ne_zero _ (h.symm.trans (no_hit y))).elim

theorem end_iff (p : Level.Sound n x) (q : Slot x) :
    spine (book x) q.val = 0 ↔ ¬∃ r, Heavy p q r :=
  ⟨fun h ⟨_,b⟩ => Nat.succ_ne_zero _ ((hit b).symm.trans h),no_hit⟩

end NR15.Tier.Fold
