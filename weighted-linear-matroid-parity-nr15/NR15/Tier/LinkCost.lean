import NR15.Tier.TrialCost

/-! A table of nearest-predecessor links. Its executable arguments are
only the number of words, side length, and the padded binary words. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Compare
open NR53 NR53.Doubling Finset

variable {I : Type*} {F : Type} [Field F] [DecidableEq F]

def fee (a : Grid Bool) (n b i : ℕ) := linkTime n b (near a b i + 1)

theorem fee_pos (a : Grid Bool) {n b : ℕ} (p : 0 < n) (q : 0 < b) (i : ℕ) :
    1 ≤ fee a n b i := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast p
  have r : (1:ℝ) ≤ b := by exact_mod_cast q
  exact one_le_mul_of_one_le_of_one_le h
    (one_le_mul_of_one_le_of_one_le (by simp) r)

abbrev LinkArg := (Grid Bool × Grid ℕ) × ℕ × ℕ

theorem paid_link (a : I → Grid Bool) (n b i : I → ℕ)
    (p : ∀ u, i u < n u) (q : ∀ u, 0 < b u) :
    Paid F (fun u => ((a u,names (a u) (n u) (b u)),b u,i u))
      (fun u => link (a u) (n u) (b u) (i u))
      (fun u => fee (a u) (n u) (b u) (i u)) := by
  let A := fun u => names (a u) (n u) (b u)
  let x := fun u => ((a u,A u),b u,i u)
  let d := fun u => near (a u) (b u) (i u)+1
  let f := fun u => pending (a u) (A u) (b u) (i u)
  let T := fun u => testTime (n u) (b u)
  let m := fun u => b u*b u+1
  have h (u) (t) : 1 ≤ T u t := test_pos (Nat.zero_lt_of_lt (p u)) (q u) _
  have test : Paid F (fun v : I × ℕ => (x v.1,v.2)) (fun v => f v.1 v.2)
      (fun v => T v.1 v.2) := by
    have y := paid_trial (F := F) (fun v : I × ℕ => a v.1) (fun v => A v.1)
      (fun v => n v.1) (fun v => b v.1) (fun v => i v.1) Prod.snd
      (fun v => p v.1) (fun v => q v.1)
    exact (Paid.input.snd.pair y).thenFixed
      (show Fixed F (fun z : ℕ × Link => decide (z.1 ≤ z.2.1 + 1)) by circuit)
      (fun v => h _ _)
  have cap : Paid F x m (fun u => T u 1) :=
    (show Fixed F (fun z : LinkArg => z.2.1*z.2.1+1) by circuit).paid _ (fun u => h u _)
  have z := variable_bracket (d := d)
    (fun u k => pending_iff (p u) _ _ k) h test
    (fun _ => Nat.succ_pos _) (fun u => Nat.succ_le_succ (near_bound _ _ _)) cap
  apply (z.grow 8 (fun u => rising_bound (Nat.succ_pos _) _ _)).seq
  exact (paid_trial a A n b i (fun u => ceiling (d u)) p q).grow 3
    (fun u => test_le (Nat.succ_pos _) _ _)

def links (a : Grid Bool) (n b : ℕ) := tab (0,0) n (link a n b)

def totalFee (a : Grid Bool) (n b : ℕ) := ∑ i ∈ range n, fee a n b i

theorem paid_links_aux (a : I → Grid Bool) (n b : I → ℕ) (p : ∀ u, 0 < n u)
    (q : ∀ u, 0 < b u) :
    Paid F (fun u => ((a u,names (a u) (n u) (b u)),n u,b u))
      (fun u => links (a u) (n u) (b u))
      (fun u => totalFee (a u) (n u) (b u)) := by
  let x := fun u => ((a u,names (a u) (n u) (b u)),n u,b u)
  let s := fun u k => tab (0,0) k (link (a u) (n u) (b u))
  let U := fun u => fee (a u) (n u) (b u)
  have h (u) (i) : 1 ≤ U u i := fee_pos _ (p u) (q u) _
  have ht : Budget (fun u => totalFee (a u) (n u) (b u)) := by
    intro u
    exact (h u 0).trans (single_le_sum (fun j _ => zero_le_one.trans (h u j)) (mem_range.mpr (p u)))
  apply Paid.amortized (U := U) (s := s) ht (fun u i _ => h _ _) 1
    (by simp [totalFee,U]) Paid.input.snd.fst
  · exact ((Fixed.num 0).pair (Fixed.num 0)).empty.paid _ ht
  · let y := fun v : Tick n => ((x v.1,v.2.val),s v.1 v.2.val)
    have w : Budget (fun v : Tick n => U v.1 v.2.val) := fun v => h _ _
    let r := Paid.input (F := F) (a := y) (T := fun v => U v.1 v.2.val)
    have c := (r.fst.fst.fst.pair (r.fst.fst.snd.snd.pair r.fst.snd)).seq
      (paid_link (fun v : Tick n => a v.1) (fun v : Tick n => n v.1) _ _ (fun v : Tick n => v.2.isLt) (fun v : Tick n => q v.1))
    exact ((r.snd.pair (r.fst.snd.pair c)).thenFixed
      (show Fixed F (fun z : Mem Link × ℕ × Link => store z.1 z.2.1 z.2.2) by circuit) w).congr (fun _ => tab_succ _ _ _)

def cost (a : Grid Bool) (n b : ℕ) := (b:ℝ)*((b:ℝ)*n) + totalFee a n b

theorem paid_links (a : I → Grid Bool) (n b : I → ℕ) (p : ∀ u, 0 < n u)
    (q : ∀ u, 0 < b u) :
    Paid F (fun u => ((a u,n u),b u)) (fun u => links (a u) (n u) (b u))
      (fun u => cost (a u) (n u) (b u)) := by
  let x := fun u => ((a u,n u),b u)
  let T := fun u => cost (a u) (n u) (b u)
  let r := Paid.input (F := F) (a := x) (T := T)
  have z : Paid F x (fun u => names (a u) (n u) (b u)) T := by
    apply (paid_names a n b p q).mono
    intro u
    exact le_add_of_nonneg_right (sum_nonneg (fun _ _ =>
      zero_le_one.trans (fee_pos _ (p u) (q u) _)))
  exact ((r.fst.fst.pair z).pair (r.fst.snd.pair r.snd)).seq
    ((paid_links_aux a n b p q).mono (fun _ => le_add_of_nonneg_left (by positivity)))

end NR15.Tier.Compare
