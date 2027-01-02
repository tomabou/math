import NR15.Tier.FoldHeavy
/-! Rank by physical bottom depth, breaking ties by slot address. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def earlier (v : Level.Index) (L : Mem ℕ) (q r : ℕ) :=
  decide (L q = L r) && (decide (lastAt v q < lastAt v r) ||
    (decide (lastAt v r = lastAt v q) && decide (r < q)))

def codes (v : Level.Index) (L : Mem ℕ) :=
  tab 0 v.1 fun q => (NR53.enumerate (earlier v L q) v.1).1

def First (q r : Slot x) := bot q < bot r ∨ bot q = bot r ∧ r.val < q.val

def group (p : Level.Sound n x) (k : ℕ) :=
  univ.filter fun q : Slot x => lev p q = k

def before (p : Level.Sound n x) (q : Slot x) :=
  (group p (lev p q)).filter fun r => First q r

theorem in_before : r ∈ before p q ↔ lev p r = lev p q ∧ First q r := by
  simp [before,group]

theorem member (p : Level.Sound n x) (q : Slot x) :
    q ∈ group p (lev p q) := by simp [group]

theorem missed (p : Level.Sound n x) (q : Slot x) :
    q ∉ before p q := by simp [in_before,First]

theorem first_lt (u : First q r) (v : lev p q = lev p r) :
    #(before p r) < #(before p q) := by
  apply card_lt_card
  refine ⟨fun s w => ?_,fun a => missed p r (a (in_before.mpr ⟨v.symm,u⟩))⟩
  obtain ⟨b,a⟩ := in_before.mp w
  refine in_before.mpr ⟨b.trans v.symm,?_⟩
  unfold First at *
  omega

theorem before_lt (p : Level.Sound n x) (q : Slot x) :
    #(before p q) < #(group p (lev p q)) :=
  card_lt_card ⟨filter_subset _ _,fun a => missed p q (a (member p q))⟩

theorem rank_unique (u : lev p q = lev p r) (v : #(before p q) = #(before p r)) :
    q = r := by
  have a : ¬First q r := fun h => (first_lt h u).ne v.symm
  have b : ¬First r q := fun h => (first_lt h u.symm).ne v
  unfold First at *
  exact Fin.ext (by omega)

theorem codes_eq (p : Level.Sound n x) (q : Slot x) :
    codes (Level.directory x) (levels (book x)) q.val = #(before p q) := by
  rw [codes,tab_in _ _ q.isLt]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro r
  simp only [earlier,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,levels_eq p,
    in_before,First]
  rw [eq_comm (a:=lev p q),eq_comm (a:=lastAt (Level.directory x) r.val)]
  rfl

end NR15.Tier.Fold
