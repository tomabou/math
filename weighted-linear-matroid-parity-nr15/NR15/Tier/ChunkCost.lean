import NR15.Tier.Chunks

/-! Charging all bundles, including the partial bundle and empty input. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def evalTime (x : Input F) (n : ℕ) :=
  ((groups n (width x):ℝ)+1)*groupTime x

omit [DecidableEq F] in
theorem width_time (x : Input F) : (width x:ℝ) ≤ groupTime x :=
  (group_budget (fun _ : Unit => x)).line () le_rfl

omit [DecidableEq F] in
theorem group_le_eval (x : Input F) (n : ℕ) : groupTime x ≤ evalTime x n :=
  le_mul_of_one_le_left ((Nat.cast_nonneg _).trans (width_time x)) (by simp)

omit [DecidableEq F] in
theorem eval_line (x : Input F) (n : ℕ) : (n:ℝ) ≤ evalTime x n := by
  have h := (group_bound n (width_pos x)).2
  apply (Nat.cast_le.mpr h).trans
  rw [Nat.cast_mul]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (width_time x)
    (by positivity) (by positivity)

variable (x : I → Input F) (n : I → ℕ) (L : I → Mem Ids) (a : I → Mem ℕ)
  (pos : ∀ i, 0 < limit (x i)) (g : ∀ i, GreedySet (x i) (n i) (L i))
  (len : ∀ i j, j < n i → (L i j).1 ≤ width (x i))

abbrev Arguments (F : Type) := (Input F × ℕ × Mem Ids) × Mem ℕ

include pos g len in
theorem paid_chunks :
    Paid F (fun i => ((x i,n i,L i),a i)) (fun i => chunks (x i) (n i) (L i) (a i))
      (fun i => evalTime (x i) (n i)) := by
  let m := fun i => width (x i)
  let d := fun i => groups (n i) (m i)
  let T := fun i => evalTime (x i) (n i)
  let U := fun i => groupTime (x i)
  have u : Budget U := (group_budget x).budget
  have h : Budget T := fun i => (u i).trans (group_le_eval _ _)
  let arg := fun i => ((x i,n i,L i),a i)
  have k : Fixed F (fun v : Arguments F => groups v.1.2.1 (width v.1.1)) := by circuit
  apply Paid.tabulate (n := d)
    (f := fun i j => bundle (x i) (m i) (sublist (n i) (m i) (L i) j) (a i))
    h u 1 _ (k.paid _ h) ((Fixed.lit (0:F)).empty.empty.paid _ h)
  · let y := fun v : Tick d => (arg v.1,v.2.val)
    let M := fun v : Tick d => m v.1
    let B := fun v : Tick d => sublist (n v.1) (m v.1) (L v.1) v.2.val
    have hb : Budget (fun v : Tick d => U v.1) := fun v => u _
    let p := Paid.input (F := F) (a := y) (T := fun v => U v.1)
    have q : Fixed F (fun z : Arguments F × ℕ => width z.1.1.1) := by circuit
    have sub : Paid F y B (fun v => U v.1) := by
      exact Fixed.payTab q ((Fixed.num 0).pair (Fixed.num 0).empty)
        (show Fixed F (fun z : (Arguments F × ℕ) × ℕ =>
          z.1.1.1.2.2 (min (z.1.2*width z.1.1.1.1+z.2) (z.1.1.1.2.1-1))) by circuit)
        _ hb (fun v => width_time _)
    apply ((p.fst.fst.fst.pair ((q.paid y hb).pair sub)).pair p.fst.snd).seq
    apply paid_bundle (fun v : Tick d => x v.1) M B
    · intro v
      exact ((g _).group v.2.isLt).ready (pos v.1) (width_pos _) le_rfl
    · intro v j r
      obtain ⟨w,b,e⟩ := sublist_mem (L := L v.1) v.2.isLt r
      unfold B
      rw [e]
      exact len v.1 _ b
  · intro i
    simp only [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (u.nonneg i)

include pos g len in
theorem paid_evaluated :
    Paid F (fun i => ((x i,n i,L i),a i)) (fun i => evaluated (x i) (n i) (L i) (a i))
      (fun i => evalTime (x i) (n i)) := by
  have p := paid_chunks x n L a pos g len
  apply (Paid.input.fst.pair p).seq
  exact Fixed.payTab Fixed.left.snd.fst (Fixed.lit (0:F)).empty
    (show Fixed F (fun z : ((Input F × ℕ × Mem Ids) × Mem (Grid F)) × ℕ =>
      z.1.2 (z.2/width z.1.1.1) (z.2%width z.1.1.1)) by circuit)
    _ (fun i => ((group_budget x).budget i).trans (group_le_eval _ _))
    (fun i => eval_line _ _)

end NR15.Tier.Builder
