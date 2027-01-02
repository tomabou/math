import NR53.Budget
import NR53.Magnitude

/-!
A finite menu of programs, selected by integer tests. To round a dimension
we only need to classify it among constantly many powers of a base.
-/
set_option autoImplicit false
namespace NR15.Rect
open NR53
variable {I : Type*} {F X Y : Type} [Field F] [DecidableEq F]
  {T : I → ℝ} {input : I → X} {result : I → Y} {k u n : I → ℕ}

theorem by_nat (b : Budget T) (p : Paid F input k T) {m : ℕ} (fit : ∀ i, k i ≤ m)
    (step : ∀ a, Paid F (fun i : {i // k i = a} => input i)
      (fun i => result i) (fun i => T i)) :
    Paid F input result T := by
  induction m generalizing I with
  | zero => exact (step 0).pull fun i => ⟨i,Nat.eq_zero_of_le_zero (fit i)⟩
  | succ m ih =>
    have t := p.thenFixed (Fixed.var.eq (.num (m+1))) b
    let S := {i // decide (k i = m+1) = false}
    have q : Paid F (fun i : S => input i) (fun i => result i) (fun i => T i) := by
      refine ih (b.pull Subtype.val) (p.pull Subtype.val) ?_ ?_
      · intro i
        have h := of_decide_eq_false i.property
        have := fit i.val
        omega
      · intro a
        exact (step a).pull (fun i : {i : S // k i = a} => ⟨i.val.val,i.property⟩)
    have r : Paid F (fun i : {i // decide (k i = m+1) = true} => input i)
        (fun i => result i) (fun i => T i) :=
      (step _).pull fun i : {i // decide (k i = m+1) = true} => ⟨i.val,of_decide_eq_true i.property⟩
    exact (Paid.choose (b:=result) (d:=result) b t r q).congr (by intro; simp)

theorem fixed_pow (d : ℕ) : Fixed F (fun n : ℕ => n^d) := by
  induction d with
  | zero => simpa using Fixed.num (F:=F) (X:=ℕ) 1
  | succ d ih => simpa only [pow_succ] using ih.times Fixed.var

def cut (u n : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => if u^m < n then m+1 else cut u n m

theorem fixed_cut (m : ℕ) : Fixed F (fun z : ℕ × ℕ => cut z.1 z.2 m) := by
  induction m with
  | zero => exact Fixed.num 0
  | succ m ih =>
    have v := Fixed.var (F:=F) (X:=ℕ × ℕ)
    exact Fixed.by_test ((v.fst.seq (fixed_pow m)).lt v.snd) (Fixed.num (m+1)) ih

theorem cut_eq {u n m : ℕ} (hu : 1 < u) (hn : n ≤ u^m) :
    cut u n m = Nat.clog u n := by
  have f := (Nat.clog_le_iff_le_pow hu).mpr hn
  induction m with
  | zero => exact (Nat.eq_zero_of_le_zero f).symm
  | succ m ih =>
    rw [cut]
    split
    next h =>
      have := (Nat.lt_clog_iff_pow_lt hu).mpr h
      omega
    next h =>
      exact ih (le_of_not_gt h) ((Nat.clog_le_iff_le_pow hu).mpr (le_of_not_gt h))

theorem pay_clog (b : Budget T) (base : Paid F input u T)
    (size : Paid F input n T) (hu : ∀ i, 1 < u i) {m : ℕ} (hn : ∀ i, n i ≤ u i^m) :
    Paid F input (fun i => Nat.clog (u i) (n i)) T :=
  ((base.pair size).thenFixed (fixed_cut m) b).congr fun i => cut_eq (hu i) (hn i)

theorem pay_two_pow (b : Budget T) (pk : Paid F input k T)
    (le : ∀ i, (k i:ℝ) ≤ T i) : Paid F input (fun i => 2^(k i) : I → ℕ) T := by
  let v := fun (_ : I) (j : ℕ) => (2:ℕ)^j
  refine Paid.loop (s:=v) (n:=k) b (U:=fun _ => 1) (fun _ => le_rfl)
    1 (by simpa using le) pk ((Fixed.num 1).paid input b) ?_
  have f := Fixed.var (F:=F) (X := (X × ℕ) × ℕ)
  exact ((f.snd.times (.num 2)).paid _ (fun _ => le_rfl)).congr
    (by intro i; simp [v,pow_succ])

end NR15.Rect
