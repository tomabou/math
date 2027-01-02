import NR15.Islet.Remainder

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


open Finset

structure Shape (x : Front.Data F) (f : Mem Bool) : Prop where
  width : x.1.2 ≤ x.1.1
  labels : ∀ i < x.1.1, x.2.1 i < x.1.1 ∧ x.2.1 (x.2.1 i) = x.2.1 i
  keep : ∀ i < x.1.1, f (x.2.1 i) = f i

def compress (x : Front.Data F) (f : Mem Bool) := cut x f (main x f)

theorem Closed.shape (g : Closed x f) : Shape x f := ⟨g.sound.valid,g.sound.names,g.group⟩

theorem Shape.named (g : Shape x f) (q : i < x.1.1) :
    names x f (main x f) i < x.1.1 ∧
    names x f (main x f) (names x f (main x f) i) = names x f (main x f) i := by
  have e (j) (t : j < x.1.1) : f j = true →
      names x f (main x f) j = x.2.1 j := fun h => names_same ⟨t,h⟩ _
  cases a : f i
  · rw [names_out q a]
    have u : main x f < x.1.1 ∧ x.2.1 (main x f) = main x f := by
      apply g.labels
      rcases largest_bound (fun _ => true) (fun j => (score x f (x.2.1 j):ℤ)) x.1.1 with t|t
      · exact t
      omega
    refine ⟨u.1,?_⟩
    cases b : f (main x f)
    · exact names_out u.1 b _
    exact (e _ u.1 b).trans u.2
  rw [e _ q a]
  have u := g.labels _ q
  exact ⟨u.1,(e _ u.1 ((g.keep _ q).trans a)).trans u.2⟩

theorem Shape.fee (g : Shape x f) : Rake.fee (compress x f) ≤ price x f := by
  let n := x.1.1
  let m := x.1.2
  let l := main x f
  let u := names x f l
  refine Nat.add_le_add_left (show cross n m u ≤ loss x f l from ?_) _
  calc
    _ ≤ ∑ i ∈ range m, (outside u n l + if u i ≠ l then n else 0) := by
      apply sum_le_sum
      intro i _
      by_cases t : u i = l
      · simp [t]
      have b : outside u n (u i) ≤ n := (card_filter_le ..).trans_eq (card_range _)
      rw [ite_eq_left t]
      exact b.trans (Nat.le_add_left ..)
    _ = loss x f l := by
      simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_range]
      change m * outside u n l + outside u m l * n = _
      rw [mul_comm,out x f l le_rfl,out x f l g.width]
      rfl

theorem Shape.fit (g : Shape x f) (b : ℕ) : Fit (compress x f) b (Rake.choose (compress x f) b) :=
  fits_of (x:=compress x f) g.width (fun i t => (g.named t).2) b


end NR15.Islet
