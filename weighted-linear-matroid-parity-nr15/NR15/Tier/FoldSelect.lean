import NR15.Tier.FoldRaw
/-! Inverse directory at the first depth and the hub. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def place (v : Level.Index) (q : ℕ) (z : Grid ℕ) : Grid ℕ :=
  store z (firstAt v q) (store (z (firstAt v q)) (headAt v q) (q+1))
def positions (v : Level.Index) := NR53.scan (fun _ _ => 0) (place v)

theorem show_place (v : Level.Index) (q : ℕ) (z : Grid ℕ) (a j : ℕ) :
    place v q z a j = if firstAt v q = a ∧ headAt v q = j then q + 1 else z a j := by
  by_cases b : firstAt v q = a
  · subst a
    simp only [place,store_same,true_and]
    by_cases h : headAt v q = j
    · simp [h]
    · rw [store_other _ _ (Ne.symm h),ite_eq_right h]
  rw [place,store_other _ _ (Ne.symm b),ite_eq_right (fun h => b h.1)]

theorem position_empty (v : Level.Index) (m d j : ℕ) :
    positions v m d j = 0 ↔ ¬∃ q, q < m ∧ firstAt v q = d ∧ headAt v q = j := by
  induction m with
  | zero => simp [positions,NR53.scan]
  | succ m ih =>
    change place v m (positions v m) d j = 0 ↔ _
    rw [show_place]
    split
    · rename_i h
      exact iff_of_false (Nat.succ_ne_zero m) (fun n => n ⟨m,lt_add_one _,h⟩)
    rename_i h
    rw [ih]
    apply not_congr
    exact ⟨fun ⟨q,l,u⟩ => ⟨q,lt_trans l (lt_add_one m),u⟩,fun ⟨q,l,u⟩ =>
      ⟨q,lt_of_le_of_ne (Nat.le_of_lt_succ l) (fun e => h (e ▸ u)),u⟩⟩

theorem position_hit (v : Level.Index) (m d j a : ℕ)
    (w : positions v m d j = a+1) :
    a < m ∧ firstAt v a = d ∧ headAt v a = j := by
  induction m with
  | zero => simp [positions,NR53.scan] at w
  | succ m ih =>
    change place v m (positions v m) d j = a+1 at w
    rw [show_place] at w
    split at w
    · rename_i h
      obtain rfl := Nat.succ.inj w
      exact ⟨lt_add_one _,h⟩
    exact ⟨lt_trans (ih w).1 (lt_add_one m),(ih w).2⟩

theorem position_iff (p : Level.Sound n x) (q : Slot x) (d j : ℕ) :
    positions (Level.directory x) (Level.directory x).1 d j = q.val+1 ↔
      top q = d ∧ (hub p q).val = j := by
  refine ⟨fun h => (position_hit _ _ _ _ _ h).2,fun a => ?_⟩
  generalize e : positions (Level.directory x) (Level.directory x).1 d j = z
  cases z with
  | zero => exact ((position_empty _ _ _ _).mp e ⟨q.val,q.isLt,a⟩).elim
  | succ b =>
    obtain ⟨m,h,w⟩ := position_hit _ _ _ _ _ e
    let r : Slot x := ⟨b,m⟩
    have u : top r = top q := h.trans a.1.symm
    have v : hub p r = hub p q := Fin.ext (w.trans a.2.symm)
    have l := common p (q:=r) (r:=q) u.le (u ▸ depth p r) le_rfl (depth p q) v
    exact congrArg Nat.succ (congrArg Fin.val l)

def pick (w : Book F) (z : Grid ℕ) (q i : ℕ) :=
  let d := lastAt w.2 q + 1
  if d ≤ Level.depth w.1 i then z d (Level.label w.1 i d) else 0

def picks (w : Book F) (z : Grid ℕ) :=
  tab (fun _ => 0) w.2.1 (fun q => tab 0 (Level.width w.1) (pick w z q))

def next (w : Book F) := picks w (positions w.2 w.2.1)

theorem next_eq (p : Level.Sound n x) (q : Slot x) (i : Fin n) :
    next (book x) q.val i.val =
      if bot q+1 ≤ Level.depth x i.val then
        positions (Level.directory x) (Level.directory x).1 (bot q+1)
          (Level.label x i.val (bot q+1)) else 0 := by
  have l : i.val < Level.width (book x).1 := p.dim.symm ▸ i.isLt
  rw [next,picks,tab_in _ _ (show q.val < (book x).2.1 from q.isLt),tab_in _ _ l,pick,
    show (book x).1 = Uncut.thin x from rfl,thin_depth,thin_label]
  rfl

theorem next_slot (m : i ∈ Core p q) (r : Slot x) :
    next (book x) q.val i.val = r.val+1 ↔ Child p q r ∧ i ∈ Body p r := by
  rw [next_eq p]
  split
  · rename_i l
    rw [position_iff p]
    constructor
    · rintro ⟨a,b⟩
      exact child_of m ⟨l,b.symm⟩ a.le (a.symm.trans_le (depth p r))
    rintro ⟨a,b⟩
    have e := in_body.mp b
    rw [a.1] at e
    exact ⟨a.1,e.2.symm⟩
  rename_i h
  refine iff_of_false (Ne.symm (Nat.succ_ne_zero _)) (fun ⟨a,b⟩ => h ?_)
  exact a.1.symm.trans_le (in_body.mp b).1

theorem next_empty (m : i ∈ Core p q) :
    next (book x) q.val i.val = 0 ↔ ¬∃ r, Child p q r ∧ i ∈ Body p r := by
  refine ⟨fun z ⟨r,a⟩ => Nat.succ_ne_zero _ (((next_slot m r).mpr a).symm.trans z),?_⟩
  intro h
  generalize w : next (book x) q.val i.val = v
  cases v with
  | zero => rfl
  | succ a =>
    have l := w
    rw [next_eq p] at l
    split at l
    · let r : Slot x := ⟨a,(position_hit _ _ _ _ _ l).1⟩
      exact (h ⟨r,(next_slot m r).mp w⟩).elim
    exact (Nat.succ_ne_zero _ l.symm).elim

end NR15.Tier.Fold
