import NR53.SeatsCost

/-! Rank the axes during the postorder scan. A stable partition moves the axes of a strict majority child to the end. At a pivot the three comparisons use size, reuse and the current rank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Heavy
open Finset Nested
variable {n m i j o k : ℕ} {X : Grid Bool} {q : Mem Bool}
  {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}

section

abbrev State := Mem ℕ × Mem ℕ × Grid ℤ
abbrev Input := (ℕ × ℕ) × Grid Bool

def size (n : ℕ) (q : Mem Bool) := (enumerate q n).1

def initial (n : ℕ) : State := (fun _ => 2,tab 0 n id,fun _ _ => 0)

def late (q : Mem Bool) (d : ℕ) (s : State) (i : ℕ) :=
  q i && decide (d < 2*s.1 i)

def tags (n : ℕ) (q : Mem Bool) (d : ℕ) (s : State) :=
  tab 0 n fun i => if late q d s i then n+s.2.1 i else s.2.1 i

def bids (n : ℕ) (s : State) : Mem ℤ :=
  tab 0 n fun i => ((2*s.1 i*n + s.2.1 i : ℕ) : ℤ)

def advance (n : ℕ) (q : Mem Bool) (o : ℕ) (s : State) : State :=
  let d := size n q
  (tab 0 n (fun i => if q i then d else s.1 i),
    (Seats.arrange n (2*n) (tags n q d s)).2.1,store s.2.2 o (bids n s))

def prefixAt (n : ℕ) (X : Grid Bool) : ℕ → State
  | 0 => initial n
  | o+1 => advance n (X o) o (prefixAt n X o)

def run (x : Input) := prefixAt x.1.2 x.2 x.1.1

def score (n : ℕ) (base : ℤ) (pin : Bool) : ℤ :=
  if pin then n+base else base

structure Ranked (n : ℕ) (s : State) : Prop where
  inj : Function.Injective (fun i : Fin n => s.2.1 i.val)
  small : ∀ i < n, s.2.1 i < n

variable {s : State} {d : ℕ}

theorem start (n : ℕ) : Ranked n (initial n) := by
  constructor
  · intro i j e
    exact Fin.ext (by simpa only [initial,tab_in _ _ i.isLt,tab_in _ _ j.isLt,id_eq] using e)
  · intro i hi
    simpa only [initial,tab_in _ _ hi,id_eq] using hi

theorem tag_bound (v : Ranked n s) : ∀ i < n, tags n q d s i ≤ 2*n := by
  intro i h
  have a := v.small i h
  rw [tags,tab_in _ _ h]
  split <;> omega

theorem Ranked.next (v : Ranked n s) : Ranked n (advance n q o s) := by
  constructor
  · intro i j e
    exact Fin.ext (Seats.unique (tag_bound (q:=q) (d:=size n q) v) i.isLt j.isLt e)
  · intro i h
    exact Seats.bounded (tag_bound (q:=q) (d:=size n q) v) h

theorem order (n : ℕ) (X : Grid Bool) (o : ℕ) : Ranked n (prefixAt n X o) := by
  induction o with
  | zero => exact start n
  | succ o ih => exact ih.next

theorem prior (v : Ranked n s) (a : i < n) (b : j < n)
    (h : late q (size n q) s i = late q (size n q) s j)
    (e : s.2.1 i < s.2.1 j) : (advance n q o s).2.1 i < (advance n q o s).2.1 j := by
  apply Seats.key_lt (tag_bound (q:=q) (d:=size n q) v) a b
  rw [tags,tab_in _ _ a,tab_in _ _ b,h]
  split <;> omega

theorem behind (v : Ranked n s) (a : i < n) (b : j < n)
    (l : late q (size n q) s i = false) (r : late q (size n q) s j = true) :
    (advance n q o s).2.1 i < (advance n q o s).2.1 j := by
  apply Seats.key_lt (tag_bound (q:=q) (d:=size n q) v) a b
  have w := v.small _ a
  rw [tags,tab_in _ _ a,tab_in _ _ b,ite_eq_right (by simp [l]),ite_eq_left r]
  omega

theorem stored (h : o < m) (n : ℕ) (X : Grid Bool) :
    (prefixAt n X m).2.2 o = bids n (prefixAt n X o) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [prefixAt,advance]
    change store _ _ _ _ = _
    by_cases e : o = m
    · subst o;rw [store_same]
    simp only [store,ite_eq_right e]
    exact ih (by omega)

theorem compare {a b : Bool} (v : Ranked n s) (u : i < n) (w : j < n)
    (h : score n (bids n s i) a ≤ score n (bids n s j) b) :
    s.1 i ≤ s.1 j ∧ (s.1 i = s.1 j → (a = true → b = true) ∧
      (b = false → s.2.1 i ≤ s.2.1 j)) := by
  have r := v.small _ u
  have t := v.small _ w
  simp only [score,bids,tab_in _ _ u,tab_in _ _ w] at h
  constructor
  · by_contra! e
    have y := Nat.mul_le_mul_right n (show 2*s.1 j+2 ≤ 2*s.1 i by omega)
    rw [Nat.add_mul] at y
    split_ifs at h <;> omega
  intro e
  rw [e] at h
  cases a <;> cases b <;> simp at h ⊢ <;> omega

end

/-! One pass over a mask, a counting sort and a scalar bid per axis. The loop saves its computed rows by single writes. -/
abbrev Step := (Input × ℕ) × State

def fee (x : Input) := (x.1.1+1:ℝ) * (2*x.1.2+1:ℝ)

theorem fixed_cast {Y : Type} {u : Y → ℕ} (a : Fixed F u) :
    Fixed F (fun y => ((u y):ℤ)) :=
  (a.scale (Fixed.int 1)).congr (fun _ => mul_one _)

theorem fixed_score {Y : Type} {a : Y → ℕ} {b : Y → ℤ} {c : Y → Bool} (w : Fixed F a) (u : Fixed F b)
    (v : Fixed F c) : Fixed F (fun y => score (a y) (b y) (c y)) :=
  v.branch ((fixed_cast w).plus u) u

set_option maxHeartbeats 1300000 in
theorem pay_advance (x : ι → Step) (t : Budget T)
    (b : ∀ i, (2*(x i).1.1.1.2+1:ℝ) ≤ T i) :
    Paid F x (fun i => advance (x i).1.1.1.2 ((x i).1.1.2 (x i).1.2) (x i).1.2 (x i).2) T := by
  have v := Fixed.var (F:=F) (X:=Step)
  have w := Fixed.var (F:=F) (X:=Step × ℕ)
  have p := v.fst.fst.fst.snd
  have mask := (w.fst.fst.fst.snd.get w.fst.fst.snd).get w.snd
  have l (i) : ((x i).1.1.1.2:ℝ) ≤ T i := by linarith [b i,Nat.cast_nonneg (α:=ℝ) (x i).1.1.1.2]
  have d := (p.enumerate mask x t l).fst
  have r := (Paid.input.pair d)
  have h := Fixed.var (F:=F) (X:=Step × ℕ)
  have a := Fixed.var (F:=F) (X:=(Step × ℕ) × ℕ)
  have u := (a.fst.fst.fst.fst.snd.get a.fst.fst.fst.snd).get a.snd
  have m := a.fst.fst.snd.fst.get a.snd
  have k := a.fst.fst.snd.snd.fst.get a.snd
  have y := u.both (a.fst.snd.lt ((Fixed.num 2).times m))
  have j := h.fst.fst.fst.fst.snd
  have g := r.seq (j.payTab (.num 0) (u.branch a.fst.snd m) _ t l)
  have z := r.seq (j.payTab (.num 0) (y.branch (a.fst.fst.fst.fst.fst.snd.inc k) k) _ t l)
  have e := ((p.pair ((Fixed.num 2).times p)).paid x t).pair z
  have a₀ (i) : (((2*(x i).1.1.1.2+1:ℕ):ℝ)) ≤ T i := by push_cast;exact b i
  have r₀ := e.seq (Seats.paid _ t l a₀)
  have j₀ := ((Fixed.num 2).times (w.fst.snd.fst.get w.snd)).times w.fst.fst.fst.fst.snd
  have y₀ := p.payTab (.int 0) (fixed_cast (j₀.inc (w.fst.snd.snd.fst.get w.snd))) x t l
  have q := Fixed.var (F:=F) (X:=Step × Mem ℤ)
  exact g.pair (r₀.snd.fst.pair ((Paid.input.pair y₀).thenFixed
    (q.fst.snd.snd.snd.put q.fst.fst.snd q.snd) t))

theorem paid (x : ι → Input) : Paid F x (fun i => run (x i)) (fun i => fee (x i)) := by
  let n := fun i => (x i).1.1
  let u := fun i => (2*(x i).1.2+1:ℝ)
  have p : Budget u := fun i => le_add_of_nonneg_left (by positivity)
  have a (i) : u i ≤ fee (x i) := le_mul_of_one_le_left
    (zero_le_one.trans (p i)) (le_add_of_nonneg_left (by positivity))
  have b := p.grow a
  have v := Fixed.var (F:=F) (X:=Input)
  refine Paid.loop (n:=n) (s:=fun i => prefixAt (x i).1.2 (x i).2) b p 1 ?_
    (v.fst.fst.paid x b) ?_ (pay_advance _ (fun j => p j.1) (fun _ => le_rfl))
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans (p i))
  have t (i) : ((x i).1.2:ℝ) ≤ fee (x i) := by
    apply le_trans _ (a i)
    unfold u
    linarith [Nat.cast_nonneg (α:=ℝ) (x i).1.2]
  exact ((Fixed.num 2).empty.paid x b).pair
    ((v.fst.snd.payTab (.num 0) Fixed.right x b t).pair ((Fixed.int 0).empty.empty.paid x b))

end NR53.Heavy
