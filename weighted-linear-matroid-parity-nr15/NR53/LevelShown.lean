import NR53.LevelFare

/-! The direct contact at the first separation of a row and a column is corrected by at most one interval of scalar updates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {x : Cabinet F}
  {h h' : Fin n → Pile F} {i j k l : Fin n} {d e q b : ℕ}
  {σ τ : Fin n → ℕ} {a₀ a₁ root : Fin n → Fin n} {z : Key n}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n} {f r : E}
variable (p : Sound n x)

section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def drift (x : Cabinet F) (i k d b : ℕ) : F :=
  let q := pick x k
  if extent x k = b ∧ b < endAt x q ∧ pivotOf x q < count x ∧ i ≠ pivotOf x q
    then fund x i (min b (max d (beginAt x q))) b * reading x (pivotOf x q) k b
    else 0

def outer (x : Cabinet F) (i k t m d e : ℕ) : F :=
  let b := boundary x i k
  if d < b ∧ visible x i t b ∧ visible x k m b
    then reading x i k b - drift x i k e b else 0

def Shown (x : Cabinet F) (σ τ : Fin n → ℕ) (T : Board F (Fin n) E V) (g : E → Key n) :=
  ∀ ⦃i k t m u v⦄, Out x T g i t u → Out x T g k m v →
    row x n i = true → row x n k = false →
    T.mat u v = outer x i.val k.val t m (σ i) (τ i)

omit p in
theorem drift_end (x : Cabinet F) (i k b : ℕ) : drift x i k b b = 0 := by
  simp [drift,fund_zero]

theorem occurs.pick (a : occurs x z d) (w : i ∈ cell x d z.2) (l : k ∈ cell x d z.2)
    (y : row x n i = true) (h : boundary x i.val k.val < origin x z) :
    boundary x z.2.val k.val = boundary x i.val k.val ∧
    extent x k.val = boundary x i.val k.val ∧ Slot x z (Level.pick x k.val) := by
  have u := nearer p (h.trans_le (a.reach p w y))
  exact ⟨u,a.lost p l ((cell_iff p.own p.order w).mp l) u h⟩

theorem Slice.on_cell (r : Slice x σ h a₀) (y : a₀ j = j) (w : a₀ i = j) :
    i ∈ cell x (σ j) j := by
  have u := r.at_site p i
  rw [r.uniform i j (w.trans y.symm),w] at u
  exact u

theorem Slice.since (r : Slice x σ h a₀) (y : a₀ j = j) (w : a₀ k = j)
    (v : σ j < extent x k.val) (u : beginAt x (pick x k.val) ≤ σ j) :
    IndexStack.wide j (fiber a₀ j) ∧ Slot x (token (row x n) a₀ j) (pick x k.val) := by
  have b := (r.extends_iff p w).mp (by rwa [r.uniform k j (w.trans y.symm)])
  have l := r.run y b
  have c := l.owner p (r.on_cell p y w)
  exact ⟨b,c.2 ▸ (before_wide p c.1).2 u⟩

end

/-! Outside the interval in which the separating column leaves its last wide group, the correction is unchanged. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (o₀ : Split h h' a₀ a₁ j)
include l₀

theorem drift_idle (y : a₀ j = j) (u : a₀ k = j) (e : σ j < b)
    (r : IndexStack.wide j (fiber a₀ j) → origin x (token (row x n) a₀ j) ≤ b)
    (i : Fin n) :
    drift x i.val k.val (σ j) b = drift x i.val k.val (σ j+1) b := by
  unfold drift
  dsimp only
  split
  next v =>
    by_cases s : beginAt x (pick x k.val) ≤ σ j
    · obtain ⟨w,h⟩ := l₀.since p y u (e.trans_eq v.1.symm) s
      have a := r w
      rw [origin,h.number p] at a
      exact absurd a (not_le.mpr v.2.1)
    have d := lt_of_not_ge s
    rw [max_eq_right d.le,max_eq_right d]
  rfl

theorem outer_idle (y : a₀ j = j)
    (r : IndexStack.wide j (fiber a₀ j) → origin x (token (row x n) a₀ j) ≤ σ j+1)
    (i k : Fin n) (t m : ℕ) :
    outer x i.val k.val t m (σ i) (σ i) = outer x i.val k.val t m (σ i) (raised σ a₀ j i) := by
  rw [raised]
  split
  next u =>
    rw [l₀.uniform i j (u.trans y.symm)]
    unfold outer
    dsimp only
    split
    next v =>
      rw [drift_idle p l₀ y ((l₀.inside p i k u y).mp v.1) v.1 (fun e => (r e).trans v.1)]
    rfl
  rfl

theorem outer_outside (u : a₀ i ≠ a₀ k) (t m e : ℕ) :
    outer x i.val k.val t m (σ i) e = 0 := by
  apply ite_eq_right
  exact fun h => u ((l₀.common_iff p _ _).mp h.1)

theorem outer_first (u : a₀ i = j) (y : a₀ j = j) (v : t ≤ σ j+1)
    (k : Fin n) (m e : ℕ) :
    outer x i.val k.val t m (σ i) e = 0 := by
  apply ite_eq_right
  rw [l₀.uniform _ _ (u.trans y.symm)]
  exact fun h => (not_lt.mpr v) (lt_of_le_of_lt h.1 h.2.1.2)

theorem outer_second (v : m ≤ σ j+1)
    (i : Fin n) (t e : ℕ) :
    outer x i.val j.val t m (σ i) e = 0 := by
  apply ite_eq_right
  intro h
  have m := (l₀.common_iff p i j).mp h.1
  have r := l₀.uniform _ _ m
  exact (not_lt.mpr v) (lt_of_le_of_lt (by rw [← r];exact h.1) h.2.2.2)

end

/-! Inside the interval each scalar contributes exactly once, and only at a row pivot distinct from the queried row. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

omit p in
theorem scalar_color (r : Branch (Front.paint n x.1.1) π h a₀ j B P t)
    (m : PlateUse.scalar a₀ j B i ≠ 0) :
    a₀ i = j ∧ row x n j = row x n i ∧ i ≠ j := by
  have u : a₀ i = j := by
    by_contra y
    exact m (by simp [PlateUse.scalar,replacePart,y])
  have d : B.scalar i ≠ 0 := by simpa [PlateUse.scalar,replacePart,u] using m
  have f := (r.info.price i u d).2
  change (if row x n j then (1:ℤ) else -1) = (if row x n i then 1 else -1) at f
  exact ⟨u,by
    cases y : row x n j <;> cases e : row x n i <;> simp [y,e] at f ⊢,by rintro rfl;exact d r.info.pinned⟩

variable (l₀ : Slice x σ h a₀) (v₀ : Branch (Front.paint n x.1.1) π h a₀ j B P t)
  (w₀ : IndexStack.wide j (fiber a₀ j))
include l₀ v₀ w₀

theorem drift_live (a : Cached n x) (u : a₀ i = j) (v : a₀ k = j) (y : row x n i = true)
    (l : boundary x i.val k.val < origin x (token (row x n) a₀ j)) :
    drift x i.val k.val (σ i) (boundary x i.val k.val) =
    drift x i.val k.val (σ i+1) (boundary x i.val k.val) +
      PlateUse.scalar a₀ j B i * reading x j.val k.val (boundary x i.val k.val) := by
  have r := l₀.run v₀.fixed w₀
  obtain ⟨_,z,b⟩ := r.pick p (l₀.on_cell p v₀.fixed u) (l₀.on_cell p v₀.fixed v) y l
  have d := (r.start p).1
  have e := (l₀.common_iff p i k).mpr (u.trans v.symm)
  rw [l₀.uniform j i (v₀.fixed.trans u.symm),onset,b.number p] at d
  rw [origin,b.number p] at l
  have h : pivotOf x (pick x k.val) = j.val := b.name p
  simp only [drift,z,l,h,max_eq_left d,max_eq_left (d.trans (Nat.le_succ _)),min_eq_right e.le,
    min_eq_right (Nat.succ_le_of_lt e)]
  by_cases s : j.val < count x ∧ i.val ≠ j.val
  · simp only [s.1,true_and,ite_eq_left s.2]
    rw [fund_add x _ (σ i) (σ i+1),fund_step l₀ v₀ a u]
    ring
  have c : PlateUse.scalar a₀ j B i = 0 := by
    by_contra m
    obtain ⟨_,q,v⟩ := scalar_color v₀ m
    exact s ⟨row_iff.mp (q.trans y),Fin.val_ne_of_ne v⟩
  simp [s,c]

end

/-! One plate supplies exactly the contacts of distinct children, evaluated at their then exposed outward endpoints. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

variable (l₀ : Slice x σ h a₀) (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (S : Ports x (raised σ a₀ j) T g)
include l₀ z₀ S

omit p l₀ in
theorem place_row {d : ℕ} (e : Out x T g i d u) (b : Out x T g k m v) :
    (placed T a₀ j B).mat u v = T.mat u v +
    if visible x i.val d (raised σ a₀ j i) ∧ visible x k.val m (raised σ a₀ j k)
      then (PlateUse.block a₀ j B) i k else 0 := by
  obtain ⟨_,_,q⟩ := z₀.ok
  exact congrArg (T.mat u v + ·) (e.plug S z₀.old q b _)

theorem shown_place (a : Shown x (raised σ a₀ j) (raised σ a₀ j) T g) :
    Shown x σ (raised σ a₀ j) (placed T a₀ j B) g := by
  have o := opening z₀.fixed z₀.branch
  intro i k d m u v e b y r
  rw [place_row z₀ S e.earlier b.earlier,a e.earlier b.earlier y r]
  by_cases f : a₀ i = j
  · rw [show raised σ a₀ j i = σ i + 1 from ite_eq_left f]
    by_cases w : a₀ k = j
    · have c := l₀.uniform _ _ (f.trans w.symm)
      have v := (l₀.common_iff p _ _).mpr (f.trans w.symm)
      rw [show raised σ a₀ j k = σ i+1 by rw [raised,ite_eq_left w,c],
        PlateUse.block,of_apply,ite_eq_left (And.intro f w)]
      by_cases ne : pin a₀ j B i = pin a₀ j B k
      · have u := (l₀.pull p o).common_iff p i k
        rw [raised,ite_eq_left f] at u
        have e : σ i+1 < boundary x i.val k.val := u.mpr ne
        simp only [pin,replacePart,ite_eq_left f,ite_eq_left w] at ne
        have t' := z₀.branch.info.distinct i f k w ne
        simp [outer,t',e,v]
      have z := (l₀.meets p o f w).mpr ne
      simp [outer,z,drift_end,reading_step l₀ z₀.branch f w]
    have z : boundary x i.val k.val ≤ σ i :=
      le_of_not_gt (fun u => w (((l₀.common_iff p _ _).mp u).symm.trans f))
    simp [PlateUse.block,w,outer,not_lt.mpr z,not_lt.mpr (z.trans (Nat.le_succ _))]
  simp [PlateUse.block,raised,f]

end

/-! Verify outward contacts at the empty board, on a reset and when creating a new paired head. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

omit p in
theorem Out.place (e : Out x T g i d u) (a : Fin n → Fin n) (j : Fin n) (B : Plate F n) :
    Out x (placed T a j B) g i d u := by
  cases e with
  | real => exact .real _
  | tip => exact .tip _

variable (l₀ : Slice x σ h a₀)
include l₀

theorem shown_empty (m : Matches (row x n) s root) (b : ∀ i k, a₀ i = a₀ k → root i = root k) :
    Shown x σ σ (Board.initial F s π) Empty.elim := by
  intro i k d t u v _ _ y r
  refine (outer_outside p l₀ (i:=i) (k:=k) ?_ d t _).symm
  intro e
  have h := ((m.equal _ _ (b _ _ e)).symm.trans ((m.label _).mpr y))
  exact Bool.false_ne_true (r.symm.trans ((m.label _).mp h))

variable (z₀ : Frame (row x n) root s π h a₀ j B P t T D g)
  (A₀ : Shown x σ (raised σ a₀ j) (placed T a₀ j B) g)
include z₀ A₀

theorem shown_reset (w : ¬IndexStack.wide j (fiber a₀ j)) :
    Shown x σ σ ((placed T a₀ j B).reset a₀ j t) g := by
  intro i k d l u v a b y r
  rw [outer_idle p l₀ z₀.branch.fixed (fun e => (w e).elim)]
  exact A₀ (a.before_reset.place ..) (b.before_reset.place ..) y r

theorem shown_new (w : IndexStack.wide j (fiber a₀ j))
    (q : ¬ marked (row x n) (previous a₀ j B h) (pin a₀ j B) (token (row x n) a₀ j)) :
    Shown x σ σ ((placed T a₀ j B).build s (PlateUse.earlier a₀ j B π) a₀ j (PlateUse.scalar a₀ j B) t)
      (Skew.cons (token (row x n) a₀ j) g) := by
  have o := opening z₀.fixed z₀.branch
  have g' := (advance_new p l₀ o w q).le
  intro i k d l u v a b y r
  rcases a.before_new with ⟨u,e,rfl⟩|⟨rfl,rfl,rfl⟩
  · rcases b.before_new with ⟨v,f,rfl⟩|⟨rfl,rfl,rfl⟩
    · rw [outer_idle p l₀ o.own (fun _ => g')]
      exact A₀ (e.place ..) (f.place ..) y r
    exact (neg_zero : -(0:F) = 0).trans (outer_second p l₀ g' _ _ _).symm
  rcases b.before_new with ⟨v,f,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact (outer_first p l₀ o.own o.own g' _ _ _).symm
  exact Bool.false_ne_true (r.symm.trans y) |>.elim

end

/-! Explicit contacts of a persistent exposed head before applying a simultaneous change of pivot. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

def shoot (x : Cabinet F) (j k d m l : ℕ) : F :=
  let b := boundary x j k
  if d < b ∧ b < l ∧ visible x k m b then reading x j k b else 0

variable (l₀ : Slice x σ h a₀) (y : a₀ j = j) (w₀ : IndexStack.wide j (fiber a₀ j))
include l₀ y w₀

theorem outer_post (r : row x n i = true) (d e : ℕ) :
    outer x i.val j.val d (origin x (token (row x n) a₀ j)) (σ i) e = 0 := by
  apply ite_eq_right
  intro v
  have m := ((l₀.common_iff p _ _).mp v.1).trans y
  have a := (l₀.run y w₀).reach p (l₀.on_cell p y m) r
  exact not_lt.mpr a v.2.2.2

theorem outer_pre (r : row x n j = true) (k : Fin n) (d e : ℕ) :
    outer x j.val k.val (origin x (token (row x n) a₀ j)) d (σ j) e =
      shoot x j.val k.val (σ j) d (origin x (token (row x n) a₀ j)) := by
  unfold outer shoot
  dsimp only
  by_cases t : σ j < boundary x j.val k.val
  · have m := ((l₀.common_iff p _ _).mp t).symm.trans y
    by_cases s : boundary x j.val k.val < origin x (token (row x n) a₀ j)
    · have h := l₀.run y w₀
      have c : visible x j.val (origin x (token (row x n) a₀ j)) (boundary x j.val k.val) :=
        (named p h).covers p (h.later p t.le s)
      obtain ⟨_,_,u⟩ := h.pick p (l₀.on_cell p y y) (l₀.on_cell p y m) r s
      have b : pivotOf x (pick x k.val) = j.val := u.name p
      simp [c,t,s,drift,b]
    have c : ¬ visible x j.val (origin x (token (row x n) a₀ j)) (boundary x j.val k.val) :=
      fun v => s v.2
    simp [c,t,s]
  simp [t]

end

/-! When the same pair is reused, the change in the direct formula is precisely the update through the pivot row. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (v₀ : Branch (Front.paint n x.1.1) π h a₀ j B P t)
  (w₀ : IndexStack.wide j (fiber a₀ j))
include l₀ v₀ w₀

theorem shoot_far (u : a₀ i = j) (y : row x n i = true)
    (v : origin x (token (row x n) a₀ j) ≤ boundary x i.val k.val) :
    shoot x j.val k.val (σ j) m (origin x (token (row x n) a₀ j)) = 0 := by
  apply ite_eq_right
  intro l
  have r := (l₀.run v₀.fixed w₀).reach p (l₀.on_cell p v₀.fixed u) y
  exact (lt_irrefl _ (together_bound p (j:=j) (l.2.1.trans_le r) (l.2.1.trans_le v)))

theorem outer_move (a : Cached n x) (u : a₀ i = j) (v : a₀ k = j) (y : row x n i = true)
    (h : Born x i d) (z : σ i+1 < d) (m : ℕ) :
    outer x i.val k.val d m (σ i) (σ i) =
    outer x i.val k.val d m (σ i) (σ i+1) -
      (if visible x i.val d (σ i+1) then PlateUse.scalar a₀ j B i else 0) *
        shoot x j.val k.val (σ j) m (origin x (token (row x n) a₀ j)) := by
  have r := l₀.run v₀.fixed w₀
  have w := l₀.uniform i j (u.trans v₀.fixed.symm)
  have b := (l₀.common_iff p _ _).mpr (u.trans v.symm)
  rcases lt_or_ge (boundary x i.val k.val) (origin x (token (row x n) a₀ j)) with g|g
  · have f : boundary x j.val k.val = boundary x i.val k.val :=
      (r.pick p (l₀.on_cell p v₀.fixed u) (l₀.on_cell p v₀.fixed v) y g).1
    have e := (l₀.run v₀.fixed w₀)
    rw [← w] at e
    have c : boundary x i.val k.val ≤ point x (token (row x n) a₀ j) i := by
      rw [point,show (token (row x n) a₀ j).2 = j from rfl,symmetric p j i]
      exact le_min g.le (g.le.trans (r.reach p (l₀.on_cell p v₀.fixed u) y))
    have t := stable_next p e b c (.inl g) h z
    simp only [outer,shoot,f,← w,b,g,true_and,t,drift_live p l₀ v₀ w₀ a u v y g]
    by_cases q : visible x i.val d (boundary x i.val k.val) <;>
      by_cases e : visible x k.val m (boundary x i.val k.val) <;> simp [q,e]
    ring
  rw [shoot_far p l₀ v₀ w₀ u y g,mul_zero,sub_zero,w]
  have l := drift_idle p l₀ v₀.fixed v (w ▸ b) (fun _ => g) i
  simp only [outer,l]

end

/-! Extend the scalar update to the full table including untouched components. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (l₀ : Slice x σ h a₀) (v₀ : Branch (Front.paint n x.1.1) π h a₀ j B P t)
  (w₀ : IndexStack.wide j (fiber a₀ j))
include l₀ v₀ w₀

theorem outer_change (a : Cached n x) (y : row x n i = true)
    (h : Born x i d) (z : raised σ a₀ j i < d) (k : Fin n) (m : ℕ) :
    outer x i.val k.val d m (σ i) (σ i) =
    outer x i.val k.val d m (σ i) (raised σ a₀ j i) -
      (if visible x i.val d (raised σ a₀ j i) then PlateUse.scalar a₀ j B i else 0) *
        shoot x j.val k.val (σ j) m (origin x (token (row x n) a₀ j)) := by
  by_cases u : a₀ i = j
  · rw [raised,ite_eq_left u] at z ⊢
    by_cases v : a₀ k = j
    · exact outer_move p l₀ v₀ w₀ a u v y h z m
    have s : a₀ i ≠ a₀ k := fun e => v (e.symm.trans u)
    have t : ¬ σ j < boundary x j.val k.val :=
      fun e => v (((l₀.common_iff p _ _).mp e).symm.trans v₀.fixed)
    simp only [outer_outside p l₀ s,shoot,t,false_and,ite_false,mul_zero,sub_zero]
  simp [raised,u,PlateUse.scalar,replacePart]

omit p l₀ v₀ w₀ in
theorem shift_entry (T : Board F (Fin n) E V) (j : Fin n) (c : Fin n → F) (u v : V) :
    T.shifted j c u v = T.mat u v - embed T.port c v * T.mat u (T.port j) -
      embed T.port c u * T.mat (T.port j) v := by
  simp only [Board.shifted,singleShear,of_apply,Pi.neg_apply]
  ring

end

/-! Link the rank change on reuse to the formula for one outward row and one outward column. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse
variable (a : Cached n x) (l₀ : Slice x σ h a₀)
  (z₀ : Frame (row x n) root (Front.paint n x.1.1) π h a₀ j B P t T D g)
  (S : Ports x (raised σ a₀ j) T g)
  (A₀ : Shown x σ (raised σ a₀ j) (placed T a₀ j B) g)
include a l₀ z₀ S A₀

theorem shown_again (q : g f = token (row x n) a₀ j) (r : T.Reusable D a₀ j f) :
    Shown x σ σ ((placed T a₀ j B).reuse j (PlateUse.scalar a₀ j B) f t) g := by
  have o := opening z₀.fixed z₀.branch
  have l := l₀.pull p o
  have w := current_wide z₀ q
  obtain ⟨_,_,b⟩ := z₀.ok
  let U := placed T a₀ j B
  let c := PlateUse.scalar a₀ j B
  let z := token (row x n) a₀ j
  have H : Out x U g j (origin x z) (T.port j) := by
    have d := Out.tip (x:=x) (g:=g) (T:=U) f
    rw [q] at d
    rw [r.top]
    exact d
  intro i k d m u v e f' y h
  have e' := e.before_reuse
  have v' := f'.before_reuse
  obtain ⟨p₀,d₀⟩ := e'.present p l z₀.old
  have P : embed T.port c v * U.mat u (T.port j) = 0 := by
    by_cases t : c k = 0
    · simp [v'.embed S z₀.old b,t]
    have a := (scalar_color z₀.branch t).2.1.trans h
    have z : U.mat u (T.port j) = 0 :=
      (A₀ (e'.place ..) H y a).trans (outer_post p l₀ o.own w y _ _)
    rw [z,mul_zero]
  have Q : embed T.port c u * U.mat (T.port j) v =
      (if visible x i.val d (raised σ a₀ j i) then c i else 0) *
        shoot x j.val k.val (σ j) m (origin x z) := by
    rw [e'.embed S z₀.old b]
    by_cases t : c i = 0
    · simp [t]
    have a := (scalar_color z₀.branch t).2.1.trans y
    exact congrArg (_ * ·) ((A₀ H (v'.place ..) a h).trans (outer_pre p l₀ o.own w a k m _))
  change U.shifted j c u v = _
  rw [shift_entry]
  change U.mat u v - embed T.port c v * U.mat u (T.port j) -
    embed T.port c u * U.mat (T.port j) v = _
  rw [P,sub_zero,Q]
  have m' : U.mat u v = _ := A₀ (e'.place ..) (v'.place ..) y h
  rw [m']
  exact (outer_change p l₀ z₀.branch w a y p₀ d₀ k m).symm

end

/-! Every outward row-to-column coefficient of the compressed history is given by the direct formula. -/
section

include p
variable {u v : V} {t m : ℕ} {s w : Fin n → ℤ}
  {π : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}
  {P : FamilyOut F (Fin n)} {B : Plate F n}
open PlateUse

theorem shown (a : Cached n x) (r : Matches (row x n) (Front.paint n x.1.1) root)
    (tr : Evolution F (row x n) root (Front.paint n x.1.1) h a₀ π T D g)
    (l : Slice x σ h a₀) : Shown x σ σ T g := by
  induction tr generalizing σ with
  | base _ v => exact shown_empty p l r v
  | fresh t prev b q ih =>
    have v := l.pull p (opening t.fixed t.branch)
    exact shown_new p l t (shown_place p l t (ports p prev v t.old) (ih v)) b q
  | again t prev b q ih =>
    have v := l.pull p (opening t.fixed t.branch)
    have c := ports p prev v t.old
    exact shown_again p a l t c (shown_place p l t c (ih v)) b q
  | reset t prev b _ ih =>
    have v := l.pull p (opening t.fixed t.branch)
    exact shown_reset p l t (shown_place p l t (ports p prev v t.old) (ih v)) b

end

end NR53.Phys.Bands.Level
