import NR53.LevelFirst

/-! Time for the two scalar tests includes enumeration, disjunctions, row scans and all array accesses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}
variable {I : Type*} {X : Type} {z : X → Cabinet F} {r s t : X → ℕ}

section
variable {A : I → ℝ} {y : I → X}

theorem fixed_width (u : Fixed F z) : Fixed F (fun x => width (z x)) :=
  u.fst.fst.fst.fst.fst.fst

theorem fixed_count (u : Fixed F z) : Fixed F (fun x => count (z x)) :=
  u.fst.fst.fst.fst.fst.snd

theorem paid_big (u : Fixed F z) (b : Fixed F r) (c : Fixed F s)
    (h : Budget A) (l : ∀ i, (width (z (y i)):ℝ) ≤ A i) :
    Paid F y (fun i => big (z (y i)) (r (y i)) (s (y i))) A := by
  have w := (fixed_apart (Fixed.left.seq u) (Fixed.left.seq b) Fixed.right
    (Fixed.left.seq c)).neg
  have m := Fixed.enumerate (fixed_width u) w y h l
  have v := Fixed.var (F:=F) (X:=Bool × ℕ)
  exact ((((fixed_depth u b).lt c).neg.paid y h).pair m.fst).thenFixed
    (v.fst.both ((Fixed.num 2).lt v.snd)) h

theorem paid_leave (u : Fixed F z) (b : Fixed F r) (c : Fixed F s) (g : Fixed F t)
    (h : Budget A) (l : ∀ i, (width (z (y i)):ℝ) ≤ A i)
    (m : ∀ i, (count (z (y i)):ℝ) ≤ A i) :
    Paid F y (fun i => leave (z (y i)) (r (y i)) (s (y i)) (t (y i))) A := by
  have w := (fixed_apart (Fixed.left.seq u) (Fixed.left.seq b) Fixed.right
    (Fixed.left.seq c)).neg.both (fixed_apart (Fixed.left.seq u) (Fixed.left.seq b)
      Fixed.right (Fixed.left.seq g))
  have d := Fixed.flagged (fixed_count u) w y h m
  have a := paid_big u b g h l
  have f := ((fixed_label u b c).eq (fixed_label u b g)).neg
  have v := Fixed.var (F:=F) (X:=Bool × Bool × Bool × Bool)
  exact ((((g.lt c).neg.paid y h).pair (a.pair ((f.paid y h).pair d)))).thenFixed
    (v.fst.both ((v.snd.fst.neg.either v.snd.snd.fst).either v.snd.snd.snd)) h

theorem paid_sole (u : Fixed F z) (b : Fixed F r) (c : Fixed F s)
    (h : Budget A) (l : ∀ i, (r (y i):ℝ) ≤ A i) :
    Paid F y (fun i => sole (z (y i)) (r (y i)) (s (y i))) A := by
  have w := (fixed_apart (Fixed.left.seq u) (Fixed.left.seq b) Fixed.right
    (Fixed.left.seq c)).neg
  exact (Fixed.flagged b w y h l).thenFixed Fixed.var.neg h

/-! The two endpoints are found in logarithmically many scans of scalar entries. The depth allowance appears only in the proof. -/
def scanRate (x : Cabinet F) : ℝ := width x + (count x:ℝ) + 1
def workRate (x : Cabinet F) : ℝ := (logFactor (heightSum x+1):ℝ) * scanRate x
def rate (x : Cabinet F) : ℝ := capacity x * workRate x

theorem scan_ge (x : Cabinet F) : 1 ≤ scanRate x := by
  unfold scanRate
  simp
  positivity

theorem work_ge (x : Cabinet F) : scanRate x ≤ workRate x :=
  le_mul_of_one_le_left (zero_le_one.trans (scan_ge x)) (by exact_mod_cast logFactor_pos _)

theorem count_le (x : Cabinet F) : (count x:ℝ) ≤ scanRate x := by unfold scanRate; linarith [Nat.cast_nonneg (α:=ℝ) (width x),Nat.cast_nonneg (α:=ℝ) (count x)]
theorem width_le (x : Cabinet F) : (width x:ℝ) ≤ scanRate x := by unfold scanRate; linarith [Nat.cast_nonneg (α:=ℝ) (width x),Nat.cast_nonneg (α:=ℝ) (count x)]

theorem paid_exit (u : Fixed F z) (b : Fixed F r) (c : Fixed F s) (y : I → X) :
    Paid F y (fun i => exitAt (z (y i)) (r (y i)) (s (y i)))
      (fun i => (logFactor (depth (z (y i)) (r (y i))+1):ℝ) * scanRate (z (y i))) := by
  have h : Budget (fun i => scanRate (z (y i))) := fun _ => scan_ge _
  have w := paid_leave (y:=fun i : I × ℕ => (y i.1,i.2)) (Fixed.left.seq u) (Fixed.left.seq b) (Fixed.left.seq c)
    Fixed.right (h.pull Prod.fst) (fun _ => width_le _) (fun _ => count_le _)
  have q := Bisect.paid (a:=y) (f:=fun i => leave (z (y i)) (r (y i)) (s (y i))) h
    ((fixed_depth u b).inc (.num 1)) w
  unfold exitAt
  exact q

theorem paid_first (u : Fixed F z) (b : Fixed F r)
    (l : ∀ i, r (y i) < count (z (y i))) :
    Paid F y (fun i => firstOf (z (y i)) (r (y i)))
      (fun i => (logFactor (depth (z (y i)) (r (y i))+1):ℝ) * scanRate (z (y i))) := by
  have h : Budget (fun i => scanRate (z (y i))) := fun _ => scan_ge _
  have w := paid_sole (y:=fun i : I × ℕ => (y i.1,i.2)) (Fixed.left.seq u) (Fixed.left.seq b) Fixed.right (h.pull Prod.fst)
    (fun i => (Nat.cast_le.mpr (l i.1).le).trans (count_le _))
  have q := Bisect.paid (a:=y) (f:=fun i => sole (z (y i)) (r (y i))) h
    ((fixed_depth u b).inc (.num 1)) w
  unfold firstOf
  exact q

end

/-! The allocation, position increment and output write use fixed operations on indices and a single array cell. -/
theorem fixed_max (a : Fixed F r) (b : Fixed F s) :
    Fixed F (fun x => max (r x) (s x)) := by
  exact (Fixed.by_test (a.lt b) b a).congr (fun x => by split <;> omega)

theorem fixed_advance {s : X → Cursor} {b : X → Entry} (u : Fixed F s) (w : Fixed F b) :
    Fixed F (fun x => advance (s x) (b x)) :=
  u.fst.pair (w.snd.snd.fst.pair ((u.snd.snd.fst.inc (.num 1)).pair
    (u.snd.snd.snd.put u.snd.snd.fst w)))

theorem fixed_onward {s : X → Cursor} (u : Fixed F s) :
    Fixed F (fun x => onward (s x)) :=
  (u.fst.inc (.num 1)).pair ((Fixed.num 0).pair u.snd.snd)

def issue (s : Cursor) (d : ℕ) (w : Bool) (f k : ℕ) :=
  if w then advance s (s.1,d,f,k) else onward s

theorem fixed_issue :
    Fixed F (fun v : Cursor × ℕ × Bool × ℕ × ℕ => issue v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2) := by
  have v := Fixed.var (F:=F) (X:=Cursor × ℕ × Bool × ℕ × ℕ)
  exact v.snd.snd.fst.branch (fixed_advance v.fst
    (v.fst.fst.pair (v.snd.fst.pair v.snd.snd.snd))) (fixed_onward v.fst)

/-! Both endpoints and the tested interval share the same cursor and stack memory. -/
section
variable {v : X → Cursor} {y : I → X}

theorem single_depth {i : ℕ} (h : i < width x) : depth x i ≤ heightSum x :=
  single_le_sum (f:=fun j : Fin (width x) => depth x j.val)
    (fun _ _ => Nat.zero_le _) (mem_univ (⟨i,h⟩ : Fin (width x)))

theorem allowance {i : ℕ} (h : i < width x) :
    (logFactor (depth x i+1):ℝ) * scanRate x ≤ workRate x :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (logFactor_mono
    (Nat.succ_le_succ (single_depth h)))) (zero_le_one.trans (scan_ge x))

theorem paid_start (u : Fixed F z) (a : Fixed F v)
    (l : ∀ i, (v (y i)).1 < count (z (y i))) (h : ∀ i, count (z (y i)) ≤ width (z (y i))) :
    Paid F y (fun i => startAt (z (y i)) (v (y i))) (fun i => workRate (z (y i))) := by
  have t : Budget (fun i => workRate (z (y i))) := fun _ => (scan_ge _).trans (work_ge _)
  have f := (paid_first (y:=y) u a.fst l).mono
    (fun i => allowance ((l i).trans_le (h i)))
  have q := Fixed.var (F:=F) (X:=ℕ × ℕ)
  unfold startAt
  exact ((a.snd.fst.paid y t).pair f).thenFixed (fixed_max q.fst q.snd) t

def proceed (x : Cabinet F) (s : Cursor) (d : ℕ) :=
  issue s d (big x s.1 d) (exitAt x s.1 d) (label x s.1 d)

theorem paid_proceed (u : Fixed F z) (a : Fixed F v) (b : Fixed F r)
    (l : ∀ i, (v (y i)).1 < width (z (y i))) :
    Paid F y (fun i => proceed (z (y i)) (v (y i)) (r (y i))) (fun i => workRate (z (y i))) := by
  have t : Budget (fun i => workRate (z (y i))) := fun _ => (scan_ge _).trans (work_ge _)
  have e := (paid_exit u a.fst b y).mono (fun i => allowance (l i))
  have g := paid_big (y:=y) u a.fst b t (fun _ => (width_le _).trans (work_ge _))
  have w := (fixed_label u a.fst b).paid y t
  have f := (a.paid y t).pair ((b.paid y t).pair (g.pair (e.pair w)))
  unfold proceed
  exact f.thenFixed fixed_issue t

/-! Once the row counter has reached the end, the program does not look at any additional row or its depth. -/
theorem paid_active (u : Fixed F z) (a : Fixed F v)
    (l : ∀ i, (v (y i)).1 < count (z (y i))) (h : ∀ i, count (z (y i)) ≤ width (z (y i))) :
    Paid F y (fun i => proceed (z (y i)) (v (y i)) (startAt (z (y i)) (v (y i))))
      (fun i => workRate (z (y i))) := by
  have b := paid_start (y:=y) u a l h
  let f := fun i => (y i,startAt (z (y i)) (v (y i)))
  have e := paid_proceed (y:=f) (Fixed.left.seq u) (Fixed.left.seq a) Fixed.right
    (fun i => (l i).trans_le (h i))
  exact (Paid.input.pair b).seq e

theorem paid_walk (u : Fixed F z) (a : Fixed F v)
    (h : ∀ i, count (z (y i)) ≤ width (z (y i))) :
    Paid F y (fun i => walk (z (y i)) (v (y i))) (fun i => workRate (z (y i))) := by
  have t : Budget (fun i => workRate (z (y i))) := fun _ => (scan_ge _).trans (work_ge _)
  have m := (a.fst.lt (fixed_count u)).paid y t
  let b := fun i => decide ((v (y i)).1 < count (z (y i)))
  have l := paid_active (y:=fun i : {i // b i = true} => y i.val) u a
    (fun i => of_decide_eq_true i.property) (fun i => h i.val)
  have r := (a.paid y t).pull (fun i : {i // b i = false} => i.val)
  have w := Paid.choose (b:=fun i => proceed (z (y i)) (v (y i)) (startAt (z (y i)) (v (y i))))
    (d:=fun i => v (y i)) t m l r
  exact w.congr (fun i => by simp only [walk,decide_eq_true_eq];rfl)

theorem fixed_capacity (u : Fixed F z) : Fixed F (fun x => capacity (z x)) :=
  ((Fixed.num 5).times (fixed_count u)).inc (.num 2)

theorem fixed_initial : Fixed F (fun _ : X => initial) := by
  have a := Fixed.num (X:=X) (F:=F) 0
  exact a.pair (a.pair (a.pair (a.pair (a.pair (a.pair a))).empty))

end

/-! One uniform machine handles the complete output. The cost includes all unsuccessful attempts and all padding after completion. -/
theorem rate_ge (x : Cabinet F) : 1 ≤ rate x := by
  have a : 1 ≤ capacity x := by unfold capacity; omega
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast a) ((scan_ge x).trans (work_ge x))

theorem paid_directory (x : I → Cabinet F) (b : ∀ i, count (x i) ≤ width (x i)) :
    Paid F x (fun i => directory (x i)) (fun i => rate (x i)) := by
  let n := fun i => capacity (x i)
  let z := fun i => trace (x i)
  have u : Budget (fun i => workRate (x i)) := fun _ => (scan_ge _).trans (work_ge _)
  have t : Budget (fun i => rate (x i)) := fun _ => rate_ge _
  let w := fun q : Tick n => ((x q.1,q.2.val),z q.1 q.2.val)
  have a := Fixed.var (F:=F) (X:=(Cabinet F × ℕ) × Cursor)
  have y := paid_walk (y:=w) a.fst.fst a.snd (fun q => b q.1)
  have l := Paid.loop (n:=n) (s:=z) t u 1
    (fun i => by simpa only [n,Nat.cast_one,one_mul,rate] using (le_refl (rate (x i))))
    ((fixed_capacity Fixed.var).paid x t) (fixed_initial.paid x t) y
  exact l.snd.snd

end NR53.Phys.Bands.Level
