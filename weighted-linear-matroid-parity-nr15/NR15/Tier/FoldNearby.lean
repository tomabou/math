import NR15.Tier.FoldCost
/-! On a given level, intersecting directory cells form exactly
one heavy chain. Name each such chain by a chosen slot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def Joined (p : Level.Sound n x) (q r : Slot x) :=
  lev p q = lev p r ∧ ∃ i, i ∈ Body p q ∧ i ∈ Body p r

theorem self (p : Level.Sound n x) (q : Slot x) : Joined p q q :=
  ⟨rfl,_,home p q,home p q⟩

theorem Joined.symm (u : Joined p q r) : Joined p r q := by
  obtain ⟨e,i,a,b⟩ := u
  exact ⟨e.symm,i,b,a⟩

theorem Joined.nest (u : Joined p q r) (d : top q ≤ top r) :
    Body p r ⊆ Body p q := by
  obtain ⟨_,i,a,b⟩ := u
  exact fun _ m => in_body.mpr (within p (in_body.mp a) (in_body.mp b) d (in_body.mp m))

theorem Joined.earlier (u : Joined p q r) (d : q ≠ r) (m : top q ≤ top r) :
    bot q < top r := by
  obtain ⟨_,i,a,b⟩ := u
  exact lt_of_not_ge fun w => d (same_slot a b m w)

theorem Joined.trans (u : Joined p q r) (v : Joined p r s) : Joined p q s := by
  refine ⟨u.1.trans v.1,?_⟩
  rcases le_total (top q) (top r) with a|a
  · obtain ⟨i,b,c⟩ := v.2
    exact ⟨i,u.nest a b,c⟩
  rcases le_total (top s) (top r) with b|b
  · obtain ⟨i,c,d⟩ := u.2
    exact ⟨i,c,v.symm.nest b d⟩
  by_contra h
  have m : Disjoint (Body p q) (Body p s) :=
    disjoint_left.mpr fun i x y => h ⟨i,x,y⟩
  have l := card_le_card (union_subset (u.symm.nest a) (v.nest b))
  rw [card_union_of_disjoint m] at l
  have e := lev_pos p q
  have f := lev_pos p s
  rw [u.1] at e
  rw [← v.1] at f
  have y := lev_more p r
  omega

theorem joined_of_heavy (h : Heavy p q r) : Joined p q r :=
  ⟨h.2,_,h.1.sub (home p r),home p r⟩

def near (w : Book F) (v : Mem ℕ) (q r : ℕ) :=
  decide (r < w.2.1) && decide (v q = v r) &&
    (inHead w q (headAt w.2 r) || inHead w r (headAt w.2 q))

theorem near_iff (p : Level.Sound n x) (q r : Slot x) :
    near (book x) (levels (book x)) q.val r.val = true ↔ Joined p q r := by
  unfold near
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,levels_eq p]
  change (r.val < (Level.directory x).1 ∧ lev p q = lev p r) ∧
    (inHead (book x) q.val (hub p r).val = true ∨ inHead (book x) r.val (hub p q).val = true) ↔ _
  rw [and_iff_right r.isLt,head_iff (p:=p),head_iff (p:=p)]
  constructor
  · rintro ⟨a,b|b⟩
    · exact ⟨a,_,b,home p r⟩
    exact ⟨a,_,home p q,b⟩
  intro h
  refine ⟨h.1,?_⟩
  exact (le_total (top q) (top r)).imp (fun a => h.nest a (home p r))
    (fun b => h.symm.nest b (home p q))

def heads (w : Book F) (v : Mem ℕ) :=
  tab 0 w.2.1 (fun q => (NR53.enumerate (near w v q) w.2.1).2 0)

def chief (q : Slot x) := heads (book x) (levels (book x)) q.val

theorem chief_exists (p : Level.Sound n x) (q : Slot x) :
    ∃ r, chief q = r.val ∧ Joined p q r := by
  let f := near (book x) (levels (book x)) q.val
  obtain ⟨i,l,_⟩ := (enumerate_spec f _).all _ q.isLt ((near_iff p q q).mpr (self p q))
  obtain ⟨m,h⟩ := (enumerate_spec f (Level.directory x).1).valid 0 (by omega)
  let r : Slot x := ⟨_,m⟩
  refine ⟨r,?_,(near_iff p q r).mp h⟩
  rw [chief,heads,tab_in _ _ (show q.val < (book x).2.1 from q.isLt)]
  rfl

theorem joined_iff (p : Level.Sound n x) (q r : Slot x) :
    chief q = chief r ↔ Joined p q r := by
  constructor
  · intro w
    obtain ⟨s,a,b⟩ := chief_exists p q
    obtain ⟨t,c,d⟩ := chief_exists p r
    obtain rfl : t = s := Fin.ext (c.symm.trans (w.symm.trans a))
    exact b.trans d.symm
  intro u
  have e : near (book x) (levels (book x)) q.val = near (book x) (levels (book x)) r.val := by
    funext j
    apply Bool.eq_iff_iff.mpr
    by_cases a : j < (Level.directory x).1
    · let s : Slot x := ⟨j,a⟩
      exact (near_iff p q s).trans ((show Joined p q s ↔ Joined p r s from
        ⟨u.symm.trans,u.trans⟩).trans (near_iff p r s).symm)
    have l : ¬j < (book x).2.1 := a
    simp [near,l]
  rw [chief,chief,heads,tab_in _ _ (show q.val < (book x).2.1 from q.isLt),
    tab_in _ _ (show r.val < (book x).2.1 from r.isLt),e]

end NR15.Tier.Fold
