import NR53.BranchOrderPrefix
import NR53.PaidSplit
import NR53.SparseKeysRun

/-! Constant-cost scalar depth and pivot tests, with a charged bisection for each queried pair. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.BranchOrder
open Finset Front Bands Packing
variable {F : Type} [Field F] {n m d t r s b : ℕ}
  {γ : Fin n → Bool} {h : Fin n → Pile F} {L : Set (Fin n)}
  {i j k : Fin n} {x : Cabinet F} {I : Type*} {T : I → ℝ}
variable {u v z : Path F}

section
variable [DecidableEq F] {X : Type} {E : X → Path F} {D : X → ℕ}

theorem fixed_label (h : Fixed F E) (g : Fixed F D) :
    Fixed F (fun x => label (E x) (D x)) := by
  have q := (h.snd.snd.snd.get (h.snd.snd.fst.dec g)).snd.fst
  exact ((g.eq (.num 0)).branch h.fst q).congr fun x => by simp [label,height]

theorem fixed_test :
    Fixed F (fun x : (Path F × Path F) × ℕ => test x.1.1 x.1.2 x.2) := by
  have v := Fixed.var (F:=F) (X:=(Path F × Path F) × ℕ)
  have p := v.snd.atMost v.fst.fst.snd.snd.fst
  have q := v.snd.atMost v.fst.snd.snd.snd.fst
  exact ((p.both q).both ((fixed_label v.fst.fst v.snd).eq (fixed_label v.fst.snd v.snd))).neg

theorem paid_reach (f : I → Path F × Path F)
    (u : ∀ i, (logFactor (height (f i).1+1):ℝ) ≤ T i) :
    Paid F f (fun i => reach (f i).1 (f i).2) T := by
  have q := Fixed.var (F:=F) (X:=Path F × Path F)
  have z := q.fst.snd.snd.fst.inc (Fixed.num 1)
  have c : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  exact (Bisect.paid (a:=f) (f:=fun i => test (f i).1 (f i).2) c z
    (fixed_test.paid _ (fun _ => le_rfl))).mono fun i => (mul_one _).le.trans (u i)

end

/-! A paid row scan. Every score is evaluated once by bisection before finding a maximizing row. -/
section
variable [DecidableEq F]
variable {A : I → Chart F} {a : Chart F} {D R : I → ℕ}

theorem fixed_read {X : Type} {w : X → Chart F} {j : X → ℕ} (l : Fixed F w)
    (r : Fixed F j) : Fixed F (fun i => readPath (w i) (j i)) := by
  have k := l.snd.fst.get r
  exact ((((k.lt l.fst.fst).branch k r).pair (l.snd.snd.get r))).congr fun i => by
    simp [readPath]

def timeOne (a : Chart F) (d : ℕ) := (a.1.2+1)*logFactor (d+1)

theorem paid_distances (A : I → Chart F) (R : I → ℕ)
    (t : ∀ i, height (readPath (A i) (R i)) ≤ D i)
    (y : ∀ i, (timeOne (A i) (D i):ℝ) ≤ T i) :
    Paid F (fun i => (A i,R i)) (fun i => distances (A i) (R i)) T := by
  let M := fun i => (A i).1.2
  let U := fun i => (logFactor (D i+1):ℝ)
  have b : Budget T := fun i => (Nat.one_le_cast.mpr (Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _))).trans (y i)
  have c : Budget U := Budget.of_nat (fun i => logFactor_pos _)
  have w (i) : M i * U i ≤ (↑(1:ℕ):ℝ)*T i := by
    rw [Nat.cast_one,one_mul]
    exact (by unfold U timeOne; rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ (M i))) :
      (M i:ℝ) * U i ≤ (timeOne (A i) (D i):ℝ)).trans (y i)
  apply Paid.tabulate (n:=M) (f:=fun i j => reach (readPath (A i) (R i)) (readPath (A i) j))
    b c 1 w Paid.input.fst.fst.snd ((Fixed.num 0).paid _ b)
  have x := Fixed.var (F:=F) (X:=(Chart F × ℕ) × ℕ)
  have z := (fixed_read x.fst.fst x.fst.snd).pair (fixed_read x.fst.fst x.snd)
  let input := fun i : Tick M => ((A i.1,R i.1),i.2.val)
  exact (z.paid input (fun i => c i.1)).seq (paid_reach _
    (fun i => Nat.cast_le.mpr (logFactor_mono (Nat.succ_le_succ (t i.1)))))

theorem paid_attach (m : I → ℕ) (w : I → Mem ℕ) (b : Budget T)
    (u : ∀ i, (m i:ℝ) ≤ T i) :
    Paid F (fun i => (m i,w i)) (fun i => attach (m i) (w i)) T := by
  let X := fun i => (m i,w i)
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ) × ℕ)
  have a := Fixed.left.argmax (.bit true) ((v.fst.snd.get v.snd).asInt) X b u
  exact a.pair ((Paid.input.snd.pair a).thenFixed (Fixed.left.get Fixed.right) b)

/-! Cost of assigning all original axis numbers. Only one table of row scores is needed for the current axis. -/
def layout (a : Chart F) := tab (0,0) a.1.1 (place a)

theorem timeOne_le (a : Chart F) (d : ℕ) : a.1.2+1 ≤ timeOne a d :=
  Nat.le_mul_of_pos_right _ (logFactor_pos _)

theorem paid_place (A : I → Chart F) (R : I → ℕ)
    (t : ∀ i, height (readPath (A i) (R i)) ≤ D i)
    (y : ∀ i, (timeOne (A i) (D i):ℝ) ≤ T i) :
    Paid F (fun i => (A i,R i)) (fun i => place (A i) (R i)) T := by
  have b (i) : ((A i).1.2:ℝ)+1 ≤ T i := by
    rw [← Nat.cast_succ]
    exact (Nat.cast_le.mpr (timeOne_le _ _)).trans (y i)
  have q : Budget T := fun i => (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (b i)
  exact (Paid.input.fst.fst.snd.pair (paid_distances A R t y)).seq
    (paid_attach _ _ q (fun i => (le_add_of_nonneg_right zero_le_one).trans (b i)))

def tableTime (a : Chart F) (d : ℕ) := (a.1.1+1)*timeOne a d

def Short (a : Chart F) (d : ℕ) := ∀ i < a.1.1, height (readPath a i) ≤ d

theorem paid_layout (A : I → Chart F) (t : ∀ i, Short (A i) (D i))
    (y : ∀ i, (tableTime (A i) (D i):ℝ) ≤ T i) :
    Paid F A (fun i => layout (A i)) T := by
  let M := fun i => (A i).1.1
  let U := fun i => (timeOne (A i) (D i):ℝ)
  have c : Budget U := Budget.of_nat (fun i => Nat.lt_of_lt_of_le (Nat.succ_pos _) (timeOne_le _ _))
  have b : Budget T := fun i => (c i).trans ((Nat.cast_le.mpr
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))).trans (y i))
  have w (i) : M i * U i ≤ (↑(1:ℕ):ℝ)*T i := by
    rw [Nat.cast_one,one_mul]
    unfold U
    rw [← Nat.cast_mul]
    exact (Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.le_succ (M i)))).trans (y i)
  apply Paid.tabulate (n:=M) (f:=fun i => place (A i)) b c 1 w Paid.input.fst.fst
    (((Fixed.num 0).pair (Fixed.num 0)).paid _ b)
  exact paid_place (I:=Tick M) (D:=fun i => D i.1) (fun i => A i.1) (fun i => i.2.val)
    (fun i => t i.1 _ i.2.isLt) (fun _ => le_rfl)

/-! Two stable counting passes give a permutation, with the original row indices in the initial segment. -/
section
open Heavy.Group

def bucket (a : Chart F) (i : ℕ) : ℕ :=
  if i < a.1.2 then i else a.1.2 + (place a i).1

def minors (n : ℕ) (l : Mem Place) := tab 0 n fun i => (l i).2
def majors (n m : ℕ) (l : Mem Place) :=
  tab 0 n fun i => if i < m then i else m + (l i).1

def ranks₁ (a : Chart F) (d : ℕ) :=
  weave a.1.1 (d+1) (tab 0 a.1.1 id) (minors a.1.1 (layout a))

def ranks (a : Chart F) (d : ℕ) :=
  weave a.1.1 (a.1.2 + a.1.2) (ranks₁ a d) (majors a.1.1 a.1.2 (layout a))

theorem identity (n : ℕ) : Permutes n (tab 0 n id) :=
  (SparseKeys.frame_shape (n,id) 0).2

theorem short_keys (h : Short a d) (i : ℕ) (e : i < a.1.1) :
    minors a.1.1 (layout a) i ≤ d+1 := by
  rw [minors,layout,tab_in _ _ e,tab_in _ _ e]
  exact (length_le a i).trans (Nat.succ_le_succ (h i e))

theorem major_eq (e : r < a.1.1) :
    majors a.1.1 a.1.2 (layout a) r = bucket a r := by
  rw [majors,layout,tab_in _ _ e,tab_in _ _ e];rfl

theorem long_keys (a : Chart F) (i : ℕ) (e : i < a.1.1) :
    majors a.1.1 a.1.2 (layout a) i ≤ a.1.2 + a.1.2 := by
  rw [major_eq e,bucket]
  have := head_le a i
  split <;> omega

theorem first_perm (h : Short a d) : Permutes a.1.1 (ranks₁ a d) :=
  weave_perm (identity _) (short_keys h)

theorem rank_perm (h : Short a d) : Permutes a.1.1 (ranks a d) :=
  weave_perm (first_perm h) (long_keys a)

theorem before (h : Short a d) (u : r < a.1.1) (v : s < a.1.1)
    (l : bucket a r < bucket a s ∨
      bucket a r = bucket a s ∧ (place a r).2 < (place a s).2) :
    ranks a d r < ranks a d s := by
  apply weave_before (first_perm h) (long_keys a) u v
  rw [major_eq u,major_eq v]
  refine l.imp_right (fun e => ⟨e.1,?_⟩)
  apply weave_before (identity _) (short_keys h) u v
  exact .inl (by rw [minors,layout,tab_in _ _ u,tab_in _ _ v,tab_in _ _ u,tab_in _ _ v];exact e.2)

/-! The computed forward and inverse permutations keep all original row slots. Increasing ranks in a fixed bucket have nondecreasing prefix lengths. -/
def undo (a : Chart F) (d : ℕ) :=
  keys a.1.1 (ranks a d) (tab 0 a.1.1 id)

theorem onto (h : Short a d) (e : t < a.1.1) : ∃ i < a.1.1, ranks a d i = t := by
  let p := fun i : Fin a.1.1 => (⟨ranks a d i.val,(rank_perm h).2 _ i.isLt⟩ : Fin a.1.1)
  have g : Function.Injective p := fun _ _ q => (rank_perm h).1 (congrArg Fin.val q)
  obtain ⟨i,z⟩ := Finite.surjective_of_injective g ⟨t,e⟩
  exact ⟨_,i.isLt,congrArg Fin.val z⟩

theorem undone (h : Short a d) (u : r < a.1.1) : undo a d (ranks a d r) = r := by
  rw [undo,keys_at (rank_perm h) _ u,tab_in _ _ u];rfl

theorem inverse (h : Short a d) (e : t < a.1.1) :
    undo a d t < a.1.1 ∧ ranks a d (undo a d t) = t := by
  obtain ⟨i,u,rfl⟩ := onto h e
  rw [undone h u]
  exact ⟨u,rfl⟩

theorem increasing (h : Short a d) (u : r < a.1.1) (v : s < a.1.1)
    (l : ranks a d r ≤ ranks a d s) :
    bucket a r ≤ bucket a s ∧ (bucket a r = bucket a s → (place a r).2 ≤ (place a s).2) :=
  ⟨le_of_not_gt fun e => l.not_gt (before h v u (.inl e)),
     fun q => le_of_not_gt fun e => l.not_gt (before h v u (.inr ⟨q.symm,e⟩))⟩

/-! Construct the two bounded sort keys and pay both stable counting passes. -/
section

abbrev SortArg := (ℕ × ℕ) × ℕ × Mem Place

def args (a : Chart F) (d : ℕ) : SortArg := (a.1,d,layout a)

def first (u : SortArg) := weave u.1.1 (u.2.1+1)
  (tab 0 u.1.1 id) (minors u.1.1 u.2.2)

def second (u : SortArg) :=
  weave u.1.1 (u.1.2+u.1.2) (first u) (majors u.1.1 u.1.2 u.2.2)

variable (U : I → SortArg) (b₀ : Budget T)
  (l : ∀ i, ((U i).1.1:ℝ) ≤ T i)
  (y : ∀ i, (((U i).2.1+1+1:ℕ):ℝ) ≤ T i)
  (g : ∀ i, (((U i).1.2+(U i).1.2+1:ℕ):ℝ) ≤ T i)

include b₀ l y
theorem first_paid : Paid F U (fun i => first (U i)) T := by
  have f := Fixed.var (F:=F) (X:=SortArg)
  have k := Fixed.var (F:=F) (X:=SortArg × ℕ)
  have c := f.fst.fst.payTab (.num 0) Fixed.right U b₀ l
  have t := f.fst.fst.payTab (.num 0) (k.fst.snd.snd.get k.snd).snd U b₀ l
  have p := (f.fst.fst.pair (f.snd.fst.inc (.num 1))).paid U b₀
  exact (p.pair (c.pair t)).seq (paid_weave _ b₀ l y)

include g
theorem second_paid : Paid F U (fun i => second (U i)) T := by
  have f := Fixed.var (F:=F) (X:=SortArg)
  have k := Fixed.var (F:=F) (X:=SortArg × ℕ)
  have t := (k.snd.lt k.fst.fst.snd).branch k.snd
    (k.fst.fst.snd.inc (k.fst.snd.snd.get k.snd).fst)
  have z := t.congr (g:=fun x : SortArg × ℕ => if x.2 < x.1.1.2 then x.2 else
    x.1.1.2 + (x.1.2.2 x.2).1) (by intro x;simp)
  have a := f.fst.fst.payTab (.num 0) z U b₀ l
  have p := (f.fst.fst.pair (f.fst.snd.inc f.fst.snd)).paid U b₀
  exact (p.pair ((first_paid U b₀ l y).pair a)).seq (paid_weave _ b₀ l g)

theorem sort_paid : Paid F U (fun i =>
    (second (U i),keys (U i).1.1 (second (U i)) (tab 0 (U i).1.1 id))) T := by
  have f := Fixed.var (F:=F) (X:=SortArg)
  have r := second_paid (F:=F) U b₀ l y g
  have a := f.fst.fst.payTab (.num 0) Fixed.right U b₀ l
  exact r.pair (((f.fst.fst.paid U b₀).pair (r.pair a)).seq
    (SparseKeys.paid_keys _ b₀ l))

end

/-! One initialization routine on just the original piles, dimensions, current pins and a supplied depth bound. -/
abbrev Output := Mem Place × Mem ℕ × Mem ℕ

def bundle (a : Chart F) (d : ℕ) : Output := (layout a,ranks a d,undo a d)
def buildTime (a : Chart F) (d : ℕ) :=
  tableTime a d + a.1.1 + (d+1+1) + (a.1.2+a.1.2+1)

theorem paid_order (A : I → Chart F) (D : I → ℕ)
    (h : ∀ i, Short (A i) (D i)) (y : ∀ i, (buildTime (A i) (D i):ℝ) ≤ T i) :
    Paid F (fun i => (A i,D i)) (fun i => bundle (A i) (D i)) T := by
  let X := fun i => (A i,D i)
  have q (i) (r : ℕ) (l : r ≤ buildTime (A i) (D i)) : (r:ℝ) ≤ T i :=
    (Nat.cast_le.mpr l).trans (y i)
  have z := paid_layout (F:=F) A h (fun i => q i _ (by unfold buildTime;omega))
  have a := Paid.input (a:=X) (F:=F) (T:=T)
  have r := a.fst.seq z
  have b : Budget T := fun i => by
    simpa only [Nat.cast_one] using q i 1 (by unfold buildTime;omega)
  have s := sort_paid (F:=F) (fun i => args (A i) (D i)) b
    (fun i => q i _ (by unfold args buildTime;dsimp;omega))
    (fun i => q i _ (by unfold args buildTime;dsimp;omega))
    (fun i => q i _ (by unfold args buildTime;dsimp;omega))
  exact r.pair ((a.fst.fst.pair (a.snd.pair r)).seq s)

end

end

end NR53.Phys.BranchOrder
