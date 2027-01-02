import NR15.Tier.FoldNearby
/-! Group each level by chain and each chain by decreasing depth. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def Consecutive (p : Level.Sound n x) (k : ℕ) (s : Ids) :=
  ∃ g : Fin s.1 ≃ Bucket p k, (∀ j, s.2 j.val = (g j).val.val) ∧
    ∀ i j, Heavy p (g i).val (g j).val → i.val = j.val+1

def Packed (p : Level.Sound n x) (y : Mem Ids) := ∀ k, Consecutive p k (y k)

namespace Track

def earlier (v : Level.Index) (L D : Mem ℕ) (q r : ℕ) :=
  decide (L q = L r) && (decide (D r < D q) || (decide (D q = D r) &&
    (decide (lastAt v q < lastAt v r) ||
    (decide (lastAt v q = lastAt v r) && decide (r < q)))))

def codes (v : Level.Index) (L D : Mem ℕ) :=
  tab 0 v.1 fun q => (NR53.enumerate (earlier v L D q) v.1).1

def First (q r : Slot x) := chief r < chief q ∨ chief q = chief r ∧ Fold.First q r
def before (p : Level.Sound n x) (q : Slot x) :=
  (group p (lev p q)).filter fun r => First q r

theorem in_before : r ∈ before p q ↔ lev p r = lev p q ∧ First q r := by
  simp [before,group]

theorem missed (p : Level.Sound n x) (q : Slot x) :
    q ∉ before p q := by simp [in_before,First,Fold.First]

theorem first_lt (u : First q r) (v : lev p q = lev p r) :
    #(before p r) < #(before p q) := by
  apply card_lt_card
  refine ⟨fun s w => ?_,fun a => missed p r (a (in_before.mpr ⟨v.symm,u⟩))⟩
  obtain ⟨b,a⟩ := in_before.mp w
  refine in_before.mpr ⟨b.trans v.symm,?_⟩
  unfold First Fold.First at *
  omega

theorem before_lt (p : Level.Sound n x) (q : Slot x) :
    #(before p q) < #(group p (lev p q)) :=
  card_lt_card ⟨filter_subset _ _,fun a => missed p q (a (member p q))⟩

theorem rank_unique (u : lev p q = lev p r) (v : #(before p q) = #(before p r)) :
    q = r := by
  have a : ¬First q r := fun h => (first_lt h u).ne v.symm
  have b : ¬First r q := fun h => (first_lt h u.symm).ne v
  unfold First Fold.First at *
  exact Fin.ext (by omega)

theorem codes_eq (p : Level.Sound n x) (q : Slot x) :
    codes (Level.directory x) (levels (book x)) (heads (book x) (levels (book x))) q.val =
      #(before p q) := by
  rw [codes,tab_in _ _ q.isLt]
  apply Names.card
  apply names_iff _ (enumerate_spec _ _)
  intro r
  simp only [earlier,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,levels_eq p,in_before]
  rw [eq_comm (a:=lev p q)]
  rfl

theorem consecutive (h : Heavy p q r) : #(before p q) = #(before p r) + 1 := by
  have a := (joined_iff p q r).mpr (joined_of_heavy h)
  have b := h.1.bot
  have m : before p q = insert r (before p r) := by
    ext s
    rw [mem_insert,in_before,in_before,← h.2]
    constructor
    · rintro ⟨e,y⟩
      by_cases t : s = r
      · exact .inl t
      refine .inr ⟨e,?_⟩
      rcases y with l|⟨l,w⟩
      · exact .inl (l.trans_eq a)
      refine .inr ⟨a.symm.trans l,?_⟩
      have j := (joined_iff p r s).mp (a.symm.trans l)
      rcases le_total (top r) (top s) with u|u
      · exact .inl ((j.earlier (Ne.symm t) u).trans_le (depth p s))
      have k := j.symm.earlier t u
      rw [h.1.1] at k
      rcases w with w|⟨w,u⟩
      · omega
      have j := (joined_iff p q s).mp l
      have e : s ≠ q := by intro eq; subst s;omega
      rcases le_total (top s) (top q) with v|v
      · have := j.symm.earlier e v
        have := depth p q
        omega
      have := j.earlier (Ne.symm e) v
      have := depth p s
      omega
    rintro (rfl|⟨e,u⟩)
    · exact ⟨h.2.symm,.inr ⟨a,.inl b⟩⟩
    refine ⟨e,?_⟩
    unfold First Fold.First at *
    omega
  rw [m,card_insert_of_notMem (missed p r)]

end Track
end NR15.Tier.Fold
