import NR15.Tier.PriceCost
import NR15.Tier.WorkBounds
import NR15.Tier.Realizations

/-! End-to-end O3 cost, including empty terminal lists. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR15.Tier.Stream Trim
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

theorem paid_any_select (n : I → ℕ) (X : I → Grid F) (a b : I → Mem ℕ)
    (w : I → Mem ℤ) (c : I → Ids) (x : I → Input F)
    (pos : ∀ i, 0 < (c i).1) (len : ∀ i, (c i).1 ≤ 13*width (x i)) :
    Paid F (arg n X a b w c)
      (fun i => Trim.select (n i) (X i) (a i) (b i) (w i) (c i))
      (fun i => work (x i) (n i)) := by
  have ht : Budget (fun i => work (x i) (n i)) :=
    (Budget.of_nat (fun i => width_pos (x i))).grow (fun i => width_bound _ _)
  have test := (show Fixed F (fun v : Arg F => decide (0 < v.1.1)) by circuit).paid
    (arg n X a b w c) ht
  let r := fun i => Trim.select (n i) (X i) (a i) (b i) (w i) (c i)
  apply Paid.congr (b := fun i => if decide (0 < n i) then r i else (fun _ => false))
  · apply Paid.choose ht test
    · let J := {i // decide (0 < n i) = true}
      let f : J → I := Subtype.val
      have g (j : J) : 0 < n (f j) := of_decide_eq_true j.property
      exact (paid_select (n ∘ f) (X ∘ f) (a ∘ f) (b ∘ f) (w ∘ f) (c ∘ f)
        (ε := 1/8) (by norm_num) g (fun j => pos _)).grow (13^3)
          (fun j => profile_bound _ _ _ (g j) (pos _) (len _))
    · exact (Fixed.bit false).empty.paid _ (fun i => ht _)
  · intro i
    by_cases e : n i = 0
    · funext j
      simp [e,Trim.select,Trim.join,tab_out]
    · simp [Nat.pos_of_ne_zero e,r]

theorem paid_result (x : I → Input F) (a : I → Mem ℕ) (n : I → ℕ) (L : I → Mem Ids)
    (pos : ∀ i, 0 < black (x i)) (g : ∀ i, GreedySet (x i) (n i) (L i))
    (len : ∀ i j, j < n i → (L i j).1 ≤ width (x i)) :
    Paid F (fun i => ((x i,a i),n i,L i))
      (fun i => result (x i) (a i) (n i) (L i))
      (fun i => work (x i) (n i)) := by
  let T := fun i => work (x i) (n i)
  let C := fun i => palette (x i) (a i) (n i) (L i)
  have u := Budget.of_nat (fun i => width_pos (x i))
  have t : Budget T := u.grow (fun i => width_bound _ _)
  have h (i) : T i ≤ 13*T i :=
    le_mul_of_one_le_left (zero_le_one.trans (t i)) (by norm_num)
  have count (i) : (n i:ℝ)*width (x i) ≤ T i :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)).trans
      (trivial_bound _ _)
  have length (i j) (e : j < n i) := Nat.cast_le (α := ℝ) |>.mpr (len i j e)
  have bound (i) : (C i).1.1 ≤ 13*width (x i) := (g i).center_bound _
  have nz (i) : 0 < (C i).1.1 := lt_of_lt_of_le (pos i) (Nat.le_add_right ..)
  have b (i) : ((C i).1.1:ℝ) ≤ 13*T i := by
    apply (Nat.cast_le.mpr (bound i)).trans
    rw [Nat.cast_mul]
    norm_num
    exact width_bound _ _
  let p := Paid.input (F := F) (a := fun i => ((x i,a i),n i,L i)) (T := T)
  have q := p.fst.fst.pair p.snd
  have k := q.seq (paid_priorities x n L t u count length)
  have z := (q.pair p.fst.snd).seq
    ((paid_evaluated x n L a (fun i => (pos i).trans_le (Nat.le_add_right ..)) g len).grow
      (2*10000^3) (U := T) (fun i => eval_bound _ _))
  have v := (paid_palette x a n L (t.grow h) u (fun i => (count i).trans (h i))
    length b).grow 13 (U := T) (by norm_num)
  have m := (((p.snd.fst.pair k).pair (v.snd.pair (z.pair v.fst)))).seq
    (paid_any_select n _ _ _ _ _ x nz bound)
  exact ((z.pair k).pair v).pair m

end NR15.Tier.Builder
