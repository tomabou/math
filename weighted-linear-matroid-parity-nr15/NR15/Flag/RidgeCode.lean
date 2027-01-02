import NR15.Flag.RidgeTime
import NR15.Tier.FoldBudget
/-! Chronological coordinates and eligibility for a chain head
from the contact-free cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands Finset NR15.Run
open NR53.Front (Cabinet)
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

def tint (w : Book F) (q i : ℕ) :=
  inHead w q i && decide (i < Level.count w.1)
def volume (w : Book F) (q : ℕ) :=
  (NR53.enumerate (tint w q) (Level.width w.1)).1
def levelsAt (w : Book F) :=
  tab 0 w.2.1 fun q => levels w q + Nat.log 2 (volume w q)

def below (w : Book F) (L : Mem ℕ) (q r : ℕ) :=
  decide (firstAt w.2 q ≤ firstAt w.2 r) && decide (L q = L r) &&
    inHead w q (headAt w.2 r)

def size (w : Book F) (L : Mem ℕ) :=
  tab 0 w.2.1 (fun q => (NR53.enumerate (below w L q) w.2.1).1)
def senior (w : Book F) (L : Mem ℕ) (q r : ℕ) :=
  below w L r q && decide (r ≠ q)
def heads (w : Book F) (L : Mem ℕ) :=
  tab false w.2.1 (fun q => decide ((NR53.enumerate (senior w L q) w.2.1).1 = 0))

theorem volume_eq (p : Level.Sound n x) (q : Slot x) :
    volume (book x) q.val = dark p q := by
  change (NR53.enumerate (tint (book x) q.val) (Level.width x)).1 =
    #(NR15.Tier.Fold.black x (Body p q))
  refine Names.card (NR15.Tier.Fold.listed p ?_)
  intro i
  rw [tint,Bool.and_eq_true,decide_eq_true_eq,head_iff (p:=p),NR15.Tier.Fold.black,mem_filter]
  rfl

theorem levelsAt_eq (p : Level.Sound n x) (q : Slot x) :
    levelsAt (book x) q.val = rank p q := by
  rw [levelsAt,tab_in _ _ (show q.val < (book x).2.1 from q.isLt),levels_eq p,volume_eq p]
  rfl

theorem below_eq (p : Level.Sound n x) (q r : Slot x) :
    below (book x) (levelsAt (book x)) q.val r.val = true ↔ under p q r := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq,levelsAt_eq p]
  change ((top q ≤ top r ∧ rank p q = rank p r) ∧
    inHead (book x) q.val (hub p r).val = true) ↔ _
  rw [head_iff (p:=p)]
  exact ⟨fun w => of_inter w.2 (home p r) w.1.2 w.1.1,
    fun w => ⟨⟨w.1,w.2.1⟩,w.2.2 (home p r)⟩⟩

theorem size_eq (p : Level.Sound n x) (q : Slot x) :
    size (book x) (levelsAt (book x)) q.val = pos p q + 1 := by
  rw [size,tab_in _ _ (show q.val < (book x).2.1 from q.isLt),← count]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  exact fun r => (below_eq p q r).trans mem_cone.symm

theorem is_root :
    root p q ↔ ∀ r, under p r q → r = q := by
  constructor
  · intro a r b
    exact b.antisymm (branches (b.2.2 (home p q)) (home p q) a b.2.1)
  rintro a ⟨r,b⟩
  have t := b.1.bot
  rw [a r b.under] at t
  exact t.false

theorem heads_eq (p : Level.Sound n x) (q : Slot x) :
    heads (book x) (levelsAt (book x)) q.val = true ↔ root p q := by
  rw [heads,tab_in _ _ (show q.val < (book x).2.1 from q.isLt),decide_eq_true_eq,is_root]
  let t := senior (book x) (levelsAt (book x)) q.val
  have a := enumerate_spec t (Level.directory x).1
  have m (r : Slot x) : t r.val = true ↔ under p r q ∧ r ≠ q := by
    simp only [t,senior,Bool.and_eq_true,decide_eq_true_eq,ne_eq,below_eq p,Fin.val_inj]
  constructor
  · intro w r e
    by_contra! y
    obtain ⟨i,h,_⟩ := a.all _ r.isLt ((m r).mpr ⟨e,y⟩)
    exact Nat.not_lt_zero _ (h.trans_eq w)
  intro w
  by_contra! y
  obtain ⟨b,d⟩ := a.valid 0 (Nat.pos_of_ne_zero y)
  obtain ⟨c,f⟩ := (m ⟨_,b⟩).mp d
  exact f (w _ c)

end NR15.Flag.Aux.Ridge

