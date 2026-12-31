import NR53.Magnitude

/-! W.1. Storing all successive truncations in reverse order takes
a linear number of array passes in the number of digits. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def truncated (n : ℕ) (w : Mem ℤ) : ℕ → Mem (Mem ℤ)
  | 0 => fun _ => w
  | k+1 =>
    let old := truncated n w k
    store old (k+1) (tab 0 n (fun j => old k j / 2))

theorem truncated_eq (n : ℕ) (w : Mem ℤ) (d : ℕ) {k i : ℕ} (hk : k ≤ d) (hi : i < n) :
    truncated n w d k i = w i / 2^k := by
  induction d generalizing k with
  | zero =>
    have : k = 0 := by omega
    simp [this,truncated]
  | succ d ih =>
    by_cases e : k = d+1
    · subst k
      simp only [truncated,store_same,tab_in _ _ hi,ih le_rfl,
        Int.ediv_ediv_of_nonneg (by positivity : (0:ℤ) ≤ 2^d),pow_succ]
    · simp only [truncated,store_other _ _ e,ih (by omega : k ≤ d)]

omit [Field F] [DecidableEq F] in
theorem truncated_input (x : Input F) (d : ℕ) {k : ℕ} (h : k ≤ d) (i : Fin x.pairs) :
    truncated x.pairs x.2.2 d k i.val = prefixCost x.weight k i :=
  truncated_eq _ _ _ h i.isLt

theorem paid_truncated (F : Type) [Field F] [DecidableEq F]
    (n d : I → ℕ) (w : I → Mem ℤ) (hn : ∀ i, 0 < n i) (hd : ∀ i, 0 < d i) :
    Paid F (fun i => ((n i,w i),d i))
      (fun i => truncated (n i) (w i) (d i))
      (fun i => (d i : ℝ) * n i) := by
  let a := fun i => ((n i,w i),d i)
  let T := fun i => (d i : ℝ)*n i
  let U := fun i => (n i : ℝ)
  have t := (Budget.of_nat hd).mul (Budget.of_nat hn)
  have u := Budget.of_nat hn
  have src := Paid.input (F := F) (a := a) (T := T)
  apply Paid.loop (s := fun i => truncated (n i) (w i)) t u 1
    (by intro i; simp [a]) src.snd (src.fst.snd.thenFixed Fixed.var.empty t)
  let arg := fun j : Tick d => ((a j.1,j.2.val),truncated (n j.1) (w j.1) j.2.val)
  have b := u.pull (fun j : Tick d => j.1)
  have x := Fixed.var (F := F) (X := (((ℕ × Mem ℤ) × ℕ) × ℕ) × Mem (Mem ℤ))
  have y := Fixed.var (F := F) (X := ((((ℕ × Mem ℤ) × ℕ) × ℕ) × Mem (Mem ℤ)) × ℕ)
  have cell := ((y.fst.snd.get y.fst.fst.snd).get y.snd).half
  have line := Fixed.payTab x.fst.fst.fst.fst (Fixed.int 0) cell arg b (fun _ => le_rfl)
  have index := (x.fst.snd.inc (.num 1)).paid arg b
  have p := Paid.input (F := F) (a := arg) (T := fun j => U j.1)
  have v := Fixed.var (F := F) (X := (Mem (Mem ℤ) × ℕ) × Mem ℤ)
  exact ((p.snd.pair index).pair line).thenFixed (v.fst.fst.put v.fst.snd v.snd) b

theorem paid_digits (F : Type) [Field F] [DecidableEq F] (r W : I → ℕ) :
    Paid F (fun i => (r i,(W i:ℤ))) (fun i => digits (r i) (W i))
      (fun i => (digits (r i) (W i) : ℝ)) := by
  let T := fun i => (digits (r i) (W i) : ℝ)
  have h : Budget T := Budget.of_nat (by intro i; unfold digits; omega)
  have src := Paid.input (F := F) (a := fun i => (r i,(W i:ℤ))) (T := T)
  have cast := src.fst.thenFixed (Fixed.var.scale (Fixed.int 1)) h
  have u := cast.congr (f := fun i => (r i:ℤ)) (by simp)
  have a := u.seq (paid_log F r h (fun i =>
    Nat.cast_le.mpr (by unfold digits; omega)))
  have b := src.snd.seq (paid_log F W h (fun i =>
    Nat.cast_le.mpr (by unfold digits; omega)))
  have v := Fixed.var (F := F) (X := ℕ × ℕ)
  exact (a.pair b).thenFixed ((v.fst.inc v.snd).inc (.num 3)) h

end NR53
