import NR53.ColumnCursor
import NR53.Amortized

/-! One pass over all cursors. The charge is the number of columns
plus the total number of individual zeroes traversed since the last pass. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Buffered
open Finset
variable {F : Type} [Field F] {r w a b x y i j : ℕ}
variable [DecidableEq F] {I : Type*} {X : Type} {T : I → ℝ} {s : ℝ}

def heads (m : Panel F) (r p : ℕ) : Mem ℕ :=
  tab 0 p fun j => lead r (column m j)

def offset (p : ℕ) (c : Mem ℕ) := ∑ i ∈ range p, (c i:ℝ)

def Ahead (m : Panel F) (r p : ℕ) (c : Mem ℕ) :=
  ∀ j < p, c j ≤ lead r (column m j)

def gapCost (m : Panel F) (r p : ℕ) (c : Mem ℕ) :=
  ((p:ℝ)+1+offset p (heads m r p)-offset p c)*((m.1:ℝ)+1)

variable {m : Panel F} {c : Mem ℕ} {p : ℕ}

omit [Field F] [DecidableEq F] in
theorem offset_nonneg (p : ℕ) (c : Mem ℕ) : 0 ≤ offset p c :=
  sum_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem heads_eq (m : Panel F) (r : ℕ) (v : j < p) :
    heads m r p j = lead r (column m j) := by simp [heads,v]

theorem Ahead.le (v : Ahead m r p c) :
    offset p c ≤ offset p (heads m r p) := by
  apply sum_le_sum
  intro j e
  rw [heads_eq _ _ (mem_range.mp e)]
  exact Nat.cast_le.mpr (v _ (mem_range.mp e))

theorem offset_bound (m : Panel F) (r p : ℕ) :
    offset p (heads m r p) ≤ (p:ℝ)*r := by
  calc
    _ ≤ ∑ _ ∈ range p, (r:ℝ) := by
      apply sum_le_sum
      intro j e
      rw [heads_eq _ _ (mem_range.mp e)]
      exact Nat.cast_le.mpr (lead_bound _ _)
    _ = _ := by simp

theorem Ahead.budget (v : Ahead m r p c) : 1 ≤ gapCost m r p c := by
  have := v.le
  exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α := ℝ) p]) (by simp)

theorem paid_heads (m : I → Panel F) (r p : I → ℕ) (c : I → Mem ℕ)
    (v : ∀ i, Ahead (m i) (r i) (p i) (c i)) :
    Paid F (fun i => (m i,r i,p i,c i)) (fun i => heads (m i) (r i) (p i))
      (fun i => gapCost (m i) (r i) (p i) (c i)) := by
  let a := fun i => (m i,r i,p i,c i)
  let f := fun i j => lead (r i) (column (m i) j)
  let s := fun i k => tab 0 k (f i)
  let U := fun i j => (((f i j-c i j:ℕ):ℝ)+1)*((m i).1+1:ℝ)
  have h : Budget (fun i => gapCost (m i) (r i) (p i) (c i)) := fun i => (v i).budget
  have u (i j) : 1 ≤ U i j := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  apply Paid.amortized (s := s) (n := p) (U := U) h (fun i j _ => u i j) 1 _
    Paid.input.snd.snd.fst
  · exact ((Fixed.num 0).empty.paid a h).congr (by intro; funext; simp [s])
  · let b := fun t : Tick p => ((a t.1,t.2.val),s t.1 t.2.val)
    let V := fun t : Tick p => U t.1 t.2.val
    have z := Paid.input (F := F) (a := b) (T := V)
    have hv : Budget V := fun _ => u _ _
    have x := z.fst.fst
    have i := z.fst.snd
    have l := (x.snd.snd.snd.pair i).thenFixed (Fixed.left.get Fixed.right) hv
    have q := (x.fst.pair (x.snd.fst.pair (i.pair l))).seq
      (paid_lead _ _ _ _ (fun t => v t.1 _ t.2.isLt))
    have w := Fixed.var (F := F) (X := Mem ℕ × ℕ × ℕ)
    exact ((z.snd.pair (i.pair q)).thenFixed (w.fst.put w.snd.fst w.snd.snd) hv).congr
      (fun t => tab_succ 0 (f t.1) t.2.val)
  · intro i
    unfold U
    rw [← sum_mul,Nat.cast_one,one_mul,gapCost]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have e : (∑ j ∈ range (p i), (((f i j - c i j : ℕ):ℝ)+1)) =
        ∑ j ∈ range (p i), (((heads (m i) (r i) (p i) j:ℝ)-c i j)+1) := by
      apply sum_congr rfl
      intro j hj
      rw [heads_eq _ _ (mem_range.mp hj),Nat.cast_sub (v i j (mem_range.mp hj))]
    rw [e,sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    unfold offset
    linarith

end NR53.Buffered
