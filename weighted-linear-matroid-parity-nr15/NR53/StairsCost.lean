import NR53.Preimages
import NR53.Amortized
import NR53.Striped

/-! Shared snapshots of a Boolean array. Each index has just one activation date. No snapshot copies the preceding array. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Stairs
open Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {f : Mem ℕ} {i k j t n m : ℕ} {v : Mem Bool} {l : Ids}

def mark (v : Mem Bool) (l : Ids) :=
  scan v (fun j y => store y (l.2 j) true)

theorem marked :
    mark v l m i = true ↔ v i = true ∨ ∃ j < m, l.2 j = i := by
  induction m with
  | zero => simp [mark,scan]
  | succ m ih =>
    change store (mark v l m) (l.2 m) true i = true ↔ _
    by_cases h : l.2 m = i
    · rw [h,store_same]
      exact iff_of_true rfl (.inr ⟨m,Nat.lt_succ_self m,h⟩)
    rw [store_other _ _ (Ne.symm h),ih]
    refine or_congr_right' (fun _ => ⟨?_,?_⟩)
    · rintro ⟨j,b,e⟩
      exact ⟨j,by omega,e⟩
    rintro ⟨j,b,e⟩
    have : j ≠ m := fun y => h (y ▸ e)
    exact ⟨j,by omega,e⟩

def add (v : Mem Bool) (l : Ids) := mark v l l.1

theorem on_date (v : Mem Bool) (f : Mem ℕ) (n j i : ℕ) :
    add v (preimages f n j) i = true ↔ v i = true ∨ i < n ∧ f i = j := by
  have p := preimages_spec f n j
  rw [add,marked]
  apply or_congr_right'
  intro _
  constructor
  · rintro ⟨t,b,rfl⟩
    exact ⟨(p.valid t b).1,of_decide_eq_true (p.valid t b).2⟩
  exact fun ⟨b,e⟩ => p.all i b (decide_eq_true e)

abbrev State := Mem Bool × Grid Bool

def next (u : Mem Ids) (j : ℕ) (a : State) : State :=
  let w := add a.1 (u j)
  (w,store a.2 j w)

def steps (u : Mem Ids) := scan ((fun _ => false),fun _ _ => false) (next u)
def masks (n m : ℕ) (f : Mem ℕ) := (steps (preimages f n) m).2

theorem front (f : Mem ℕ) (n j i : ℕ) :
    (steps (preimages f n) j).1 i = true ↔ i < n ∧ f i < j := by
  induction j with
  | zero => simp [steps,scan]
  | succ j ih =>
    change add (steps (preimages f n) j).1 (preimages f n j) i = true ↔ _
    rw [on_date,ih]
    omega

theorem read (f : Mem ℕ) (n : ℕ) (b : j < m) (i : ℕ) :
    masks n m f j i = true ↔ i < n ∧ f i ≤ j := by
  induction m,b using Nat.le_induction with
  | base =>
    change store _ j (steps (preimages f n) (j+1)).1 j i = true ↔ _
    rw [store_same,front,Nat.lt_succ_iff]
  | succ m r ih =>
    change store (masks n m f) m _ j i = true ↔ _
    rw [store_other _ _ (Nat.ne_of_lt r),ih]

/-! Each axis is charged at its activation time at most once. -/
theorem count (f : Mem ℕ) (n m : ℕ) :
    ∑ j ∈ range m, (preimages f n j).1 ≤ n := by
  induction n with
  | zero => simp [preimages,scan]
  | succ n ih =>
    have e (j) : (preimages f (n+1) j).1 =
        (preimages f n j).1 + (if j = f n then 1 else 0) := by
      change (store (preimages f n) (f n) (pushId n (preimages f n (f n))) j).1 = _
      by_cases t : j = f n
      · rw [t,store_same,ite_eq_left rfl]; rfl
      rw [store_other _ _ t,ite_eq_right t,Nat.add_zero]
    simp only [e,sum_add_distrib]
    apply Nat.add_le_add ih
    simp only [sum_ite_eq',mem_range]; split <;> omega

def price (n m : ℕ) : ℝ := (n:ℝ)+m+1
def fee (u : Mem Ids) (j : ℕ) := ((u j).1:ℝ)+1

theorem budget (n m : ℕ) : 1 ≤ price n m := le_add_of_nonneg_left (by positivity)
theorem covers (f : Mem ℕ) (n m : ℕ) :
    ∑ j ∈ range m, fee (preimages f n) j ≤ price n m := by
  simp only [fee,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Nat.cast_sum]
  exact (add_le_add (Nat.cast_le.mpr (count f n m)) le_rfl).trans
    (le_add_of_nonneg_right zero_le_one)

/-! The program constructs all snapshots in time linear in the two dimensions added together. -/
abbrev Arg := ℕ × Mem Ids
abbrev Data := (ℕ × ℕ) × Mem ℕ

theorem paid_add (a : I → Mem Bool × Ids) (b : Budget T)
    (h : ∀ i, ((a i).2.1:ℝ) ≤ T i) :
    Paid F a (fun i => add (a i).1 (a i).2) T := by
  have u := Fixed.var (F:=F) (X:=Mem Bool × Ids)
  have v := Fixed.var (F:=F) (X:=((Mem Bool × Ids) × ℕ) × Mem Bool)
  exact u.snd.fst.payScan u.fst
    (v.snd.put (v.fst.fst.snd.snd.get v.fst.snd) (.bit true)) a b h

theorem paid_next (a : I → (Arg × ℕ) × State) :
    Paid F a (fun i => next (a i).1.1.2 (a i).1.2 (a i).2)
      (fun i => fee (a i).1.1.2 (a i).1.2) := by
  let B := fun i => fee (a i).1.1.2 (a i).1.2
  have b : Budget B := fun _ => le_add_of_nonneg_left (by positivity)
  have q := Fixed.var (F:=F) (X:=(Arg × ℕ) × State)
  have z := (q.snd.fst.pair (q.fst.fst.snd.get q.fst.snd)).paid a b
  have m := z.seq (paid_add _ b (fun _ => le_add_of_nonneg_right zero_le_one))
  have f := Fixed.var (F:=F) (X:=((Arg × ℕ) × State) × Mem Bool)
  exact (Paid.input.pair m).thenFixed (f.snd.pair
    (f.fst.snd.snd.put f.fst.fst.snd f.snd)) b

theorem paid_masks (a : I → Data) :
    Paid F a (fun i => masks (a i).1.1 (a i).1.2 (a i).2)
      (fun i => price (a i).1.1 (a i).1.2) := by
  let q := fun i => preimages (a i).2 (a i).1.1
  let u := fun i => ((a i).1.2,q i)
  let t := fun i => price (a i).1.1 (a i).1.2
  have b : Budget t := fun _ => budget _ _
  have x := Fixed.var (F:=F) (X:=Data)
  have y := Fixed.var (F:=F) (X:=Data × ℕ)
  have p := x.fst.fst.preimages (y.fst.snd.get y.snd) a b (fun i =>
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right zero_le_one))
  have g : Paid F a u t := (x.fst.snd.paid a b).pair p
  have r := Fixed.var (F:=F) (X:=Arg)
  have init := (Fixed.bit false (F:=F) (X:=Arg)).empty
  have m : Paid F u (fun i => steps (q i) (a i).1.2) t := by
    refine Paid.amortized (n:=fun i => (a i).1.2) (s:=fun i => steps (q i))
      (U:=fun i => fee (q i)) b (fun _ _ _ => le_add_of_nonneg_left (by positivity))
      1 ?_ (r.fst.paid u b) ((init.pair init.empty).paid u b) (paid_next _)
    intro i
    rw [Nat.cast_one,one_mul]
    exact covers _ _ _
  exact g.seq m.snd

end NR53.Stairs
