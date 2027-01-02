import NR53.HeldReleaseCost
import NR53.HeldComposeCost
import NR53.HeldStop
import NR53.PendingEstimate

/-! An adaptive numerical interface. The tag selects a full transfer, a pair transfer, a pair composition, a single shear, or a five-scalar query. The action projected to W.6 records only scheduling data. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online
open Finset Windows.Pending
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j h r s t w c : ℕ} {B A : Grid F}
variable {δ : ℝ} {b o : Bool} {l : ℕ} {z : Frame F}

section

abbrev Command (F : Type) := ((ℕ × ℕ) × Bool × Bool) × ((ℕ × ℕ) × F × Block F) ×
  Mem Bool × (Offset F × Mem ℕ × Mem ℤ) × Ray F × Ray F

def time (q : Command F) := q.1.1.1
def tag (q : Command F) := q.1.1.2
def dir (q : Command F) := q.1.2.1
def family (q : Command F) := q.1.2.2
def first (q : Command F) := q.2.1.1.1
def second (q : Command F) := q.2.1.1.2
def scalar (q : Command F) := q.2.1.2.1
def matrix (q : Command F) := q.2.1.2.2
def marks (q : Command F) := q.2.2.1

def marker (q : Command F) : Action F :=
  (((time q,decide (tag q = 0)),dir q,family q),
    (if tag q = 0 then first q else 0,0),0,marks q,fun _ => 0)

def ask (z : Frame F) (q : Command F) : Ask F :=
  ((z,q.2.2.2.1),q.2.1.1,q.2.2.2.2)

def refresh (z : Frame F) (s k : ℕ) (q : Command F) : Frame F :=
  (z.1,before z.1.1 z.1.2 s k z.2.1 (marker q),z.2.2)

def idle : Answers F := (0,0,0,0,0)

def update (z : Frame F) (q : Command F) : Frame F :=
  if decide (tag q = 0) then release z (dir q) (family q) (first q) (marks q)
  else if decide (tag q = 1) then peel z (dir q) (first q) (second q)
  else if decide (tag q = 2) then rotate z (dir q) (first q) (second q) (matrix q)
  else if decide (tag q = 3) then shear z (dir q) (first q) (second q) (scalar q)
  else z

def response (z : Frame F) (q : Command F) : Answers F :=
  if decide (tag q < 4) then idle else report (ask z q)

def issue (z : Frame F) (s k : ℕ) (q : Command F) :=
  let y := refresh z s k q
  (response y q,update y q)

def init (n p : ℕ) (B : Grid F) : Frame F :=
  ((n,p),start B,tab (site 0) n site,tab (site 0) p site)

variable {q : Command F}

@[simp] theorem dim : (update z q).1 = z.1 := by
  unfold update;split_ifs <;> rfl

@[simp] theorem issue_dim : (issue z s k q).2.1 = z.1 := dim

theorem init_stored : Stored (init n p B) w := by
  have a (n : ℕ) : Fits n (tab (site 0 : Ray F) n site) := by
    intro i h;rw [tab_in _ _ h];exact site_in h
  exact ⟨start_ok,by simp [init,Short,Light,start,clean,blank,Windows.Sparse,Windows.group],
    a n,a p⟩

theorem init_view (a : i < n) (e : j < p) :
    Held.view (init n p B) i j = B i j := by
  simp only [Held.view,init,express,tab_in _ _ a,tab_in _ _ e,probe_sites,read_start]

end

/-! Legality conditions refer only to addresses and to the current pair of direction arrays. A flush changes none of them. -/
section
variable {q : Command F} {y : Frame F}

structure Query (p : ℕ) (q : Command F) : Prop where
  source : FixedSources p q.2.2.2.1.1
  row : first q < p
  col : second q < p
  left : In p q.2.2.2.2.1
  right : In p q.2.2.2.2.2

structure Admits (z : Frame F) (q : Command F) : Prop where
  send : tag q = 0 → Single z (dir q) (first q) (marks q)
  pair : tag q = 1 → Apart z (dir q) (first q) (second q)
  one : 2 ≤ tag q → tag q < 4 → first q < width z (dir q)
  two : 2 ≤ tag q → tag q < 4 → second q < width z (dir q)
  diff : tag q = 2 → first q ≠ second q
  left : tag q = 2 → WithinPair (first q) (second q) (Held.side z (dir q) (first q))
  right : tag q = 2 → WithinPair (first q) (second q) (Held.side z (dir q) (second q))
  centered : tag q = 3 → Centered (first q) (second q) (Held.side z (dir q) (first q))
  source : tag q = 3 → Held.side z (dir q) (second q) = site (second q)
  query : 4 ≤ tag q → Query z.1.2 q

theorem Query.safe (e : Query z.1.2 q) (h : Stored z w) : Safe (ask z q) w :=
  ⟨h,e.source,e.row,e.col,e.left,e.right⟩

theorem Admits.move (e : Admits y q) (d : z.1 = y.1) (a : z.2.2 = y.2.2) : Admits z q := by
  obtain ⟨n,z,L⟩ := z
  obtain ⟨p,y,R⟩ := y
  change n = p at d
  change L = R at a
  subst p R
  exact ⟨fun g => ⟨(e.send g).inside,(e.send g).marked,(e.send g).rest⟩,
    fun g => ⟨(e.pair g).one,(e.pair g).two,(e.pair g).diff,(e.pair g).rest⟩,
    e.one,e.two,e.diff,e.left,e.right,e.centered,e.source,e.query⟩

theorem Admits.refresh (e : Admits z q) : Admits (Online.refresh z s k q) q :=
  e.move rfl rfl

theorem update_sides (d : z.1 = y.1) (a : z.2.2 = y.2.2) :
    (update z q).2.2 = (update y q).2.2 := by
  obtain ⟨n,z,L⟩ := z
  obtain ⟨p,y,R⟩ := y
  change n = p at d
  change L = R at a
  subst p R
  unfold update
  split_ifs <;> rfl

theorem Stored.refreshed (v : Stored z w) (e : Ready z.1.1 z.1.2 s c z.2.1) :
    Stored (refresh z s k q) (c*s) :=
  ⟨e.before_step.good,e.before_step.light,v.left,v.right⟩

theorem Admits.stored (e : Admits z q) (v : Stored z w) : ∃ t, Stored (update z q) t := by
  unfold update
  split_ifs with g h l a
  · exact ⟨_,v.release⟩
  · exact ⟨_,v.peel⟩
  · have i := of_decide_eq_true l
    exact ⟨_,v.rotate (e.one (by omega) (by omega)) (e.two (by omega) (by omega))⟩
  · have i := of_decide_eq_true a
    exact ⟨_,v.shear (e.one (by omega) (by omega)) (e.two (by omega) (by omega))⟩
  · exact ⟨w,v⟩

/-! Reference semantics for a fully expanded rectangular matrix. A transfer and a query are exact no-ops. Shears and pair compositions are ordinary linear row or column operations. -/
def Picture (z : Frame F) (B : Grid F) :=
  ∀ i < z.1.1, ∀ j < z.1.2, Held.view z i j = B i j

def atDir (B : Grid F) (b : Bool) (i j : ℕ) := B (axis b i j) (axis b j i)

def rotated (B : Grid F) (r t : ℕ) (M : Block F) (i j : ℕ) :=
  if i = r then M.1.1 * B r j + M.1.2 * B t j
  else if i = t then M.2.1 * B r j + M.2.2 * B t j else B i j

def sheared (B : Grid F) (i r : ℕ) (x : F) (k j : ℕ) :=
  if k = i then B i j + x * B r j else B k j

def explicit (B : Grid F) (q : Command F) : Grid F :=
  let b := dir q
  let r := first q
  let t := second q
  if tag q = 2 then atDir (rotated (atDir B b) r t (matrix q)) b
  else if tag q = 3 then atDir (sheared (atDir B b) r t (scalar q)) b else B

theorem Picture.orient (u : Picture z B) (a : i < width z b) (e : j < other z b) :
    oriented z b i j = atDir B b i j :=
  u _ (line_inside b a e).1 _ (line_inside b a e).2

theorem Picture.refresh (u : Picture z B) (v : Stored z w)
    (e : Ready z.1.1 z.1.2 s c z.2.1) : Picture (Online.refresh z s k q) B := by
  have a : Represents z.1.1 z.1.2 z.2.1 (read z.2.1) := fun _ _ _ _ => rfl
  intro i l j g
  refine Eq.trans ?_ (u i l j g)
  exact probe_congr (v.left i l) (v.right j g) (a.before_step e)

theorem reorient (b : Bool) (z : Frame F) (i j : ℕ) :
    Held.view z i j = oriented z b (axis b i j) (axis b j i) := by cases b <;> rfl

theorem Picture.rotate (u : Picture z B) (a : r < width z b) (e : t < width z b)
    (d : r ≠ t) (g : WithinPair r t (Held.side z b r)) (h : WithinPair r t (Held.side z b t))
    (M : Block F) :
    Picture (Held.rotate z b r t M) (atDir (rotated (atDir B b) r t M) b) := by
  intro i l j f
  have v := axis_lt b (show j < z.1.2 from f) (show i < z.1.1 from l)
  rw [reorient b,oriented_rotate d g h,u.orient a v,u.orient e v,
    u.orient (axis_lt b l f) v]
  rfl

theorem Picture.shear (u : Picture z B) (a : i < width z b) (e : r < width z b)
    (d : Centered i r (Held.side z b i)) (g : Held.side z b r = site r) (v : F) :
    Picture (Held.shear z b i r v) (atDir (sheared (atDir B b) i r v) b) := by
  intro k l j f
  have h := axis_lt b (show j < z.1.2 from f) (show k < z.1.1 from l)
  rw [reorient b,oriented_shear d g,u.orient a h,u.orient e h,u.orient (axis_lt b l f) h]
  rfl

end

end NR53.Held.Online
