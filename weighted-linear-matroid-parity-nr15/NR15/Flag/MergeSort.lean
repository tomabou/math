import NR15.Flag.MergePass

/-! Index list of a stable comparison sort. The inverse permutation
is recovered by a single scatter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Merge
open NR53 NR15.Run Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k t m n w : ℕ}
    {q : Mem ℤ} {x g : Mem ℕ}
    {ι : Type*} {T : ι → ℝ}


structure Perm (n : ℕ) (x : Mem ℕ) : Prop where
  inside : ∀ i < n, x i < n
  covers : ∀ j < n, ∃ i < n, x i = j

theorem Perm.inj (h : Perm n x) : Set.InjOn x (range n) := by
  let e := fun i : Fin n => (⟨x i.val,h.inside _ i.isLt⟩ : Fin n)
  have g : Function.Surjective e := by
    intro j
    obtain ⟨i,v,t⟩ := h.covers j.val j.isLt
    exact ⟨⟨i,v⟩,Fin.ext t⟩
  intro i p j r t
  have h : e ⟨i,mem_range.mp p⟩ = e ⟨j,mem_range.mp r⟩ := Fin.ext t
  exact congrArg Fin.val ((Finite.injective_iff_surjective.mpr g) h)

theorem block (u : 0 < w) (v : i < n) :
    ∃ j < count n w, start n (2*w) j ≤ i ∧ i < start n (2*w) (j+1) := by
  refine ⟨i/(2*w),Nat.lt_succ_of_le (Nat.div_le_div_right v.le),?_,?_⟩
  · exact (min_le_right _ _).trans (Nat.mul_div_le _ _)
  exact lt_min v (Nat.lt_mul_div_succ _ (by omega : 0 < 2*w))

theorem Perm.pass (b : Perm n x) (u : 0 < w) (h : runs q x n w) :
    Perm n (Merge.pass q x n w) := by
  constructor
  · intro i v
    obtain ⟨j,d,p,r⟩ := block u v
    obtain ⟨k,_,l,e⟩ := (written h d).fromSource i p r
    exact e.symm.trans_lt (b.inside k (l.trans_le start_le))
  intro j v
  obtain ⟨i,c,rfl⟩ := b.covers j v
  obtain ⟨j,d,p,r⟩ := block u c
  obtain ⟨k,_,l,e⟩ := (written h d).seen i p r
  exact ⟨k,l.trans_le start_le,e⟩

abbrev Pair := ℕ × Mem ℕ

def next (q : Mem ℤ) (n : ℕ) (z : Pair) : Pair := (2*z.1,pass q z.2 n z.1)
def levels (q : Mem ℤ) (n : ℕ) :=
  scan (1,tab 0 n id) (fun _ => next q n)
def sort (q : Mem ℤ) (n : ℕ) := (levels q n (logFactor n+1)).2

theorem good (q : Mem ℤ) (n t : ℕ) : (levels q n t).1 = 2^t ∧
    Perm n (levels q n t).2 ∧ runs q (levels q n t).2 n (levels q n t).1 := by
  induction t with
  | zero =>
    refine ⟨rfl,⟨?_,?_⟩,?_⟩
    · intro i d; simp [levels,scan,d]
    · exact fun j d => ⟨j,d,tab_in _ _ d⟩
    intro i j k l d v
    change min n (1*i) ≤ j at l
    change k < min n (1*(i+1)) at v
    have : j = k := by omega
    rw [this]
  | succ t ih =>
    obtain ⟨p,b,h⟩ := ih
    have u : 0 < (levels q n t).1 := p.symm ▸ pow_pos (by decide) t
    exact ⟨(congrArg (2*·) p).trans (pow_succ' _ _).symm,b.pass u h,sorted u h⟩

theorem perm (q : Mem ℤ) (n : ℕ) : Perm n (sort q n) := (good q n _).2.1

theorem up (q : Mem ℤ) (n : ℕ) : Up q (sort q n) 0 n := by
  obtain ⟨u,_,h⟩ := good q n (logFactor n + 1)
  have p : n+2 < 2^(logFactor n + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  specialize h 0
  simpa only [sort,start,u,mul_zero,_root_.min_zero,zero_add,mul_one,
    min_eq_left (show n ≤ 2^(logFactor n+1) by omega)] using h

end NR15.Flag.Merge
