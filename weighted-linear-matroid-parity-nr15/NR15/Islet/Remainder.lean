import NR15.Islet.Seed
import NR15.Spindle.Pay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Islet

open NR53 NR53.Front NR15.Scan
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h b p q u v : ℕ} {a d : Desk F} {x : Front.Data F}
  {z : Front.Job F} {f : Mem Bool} {σ : Mem ℕ}
open NR15.Rake


def norm (x : Front.Data F) (f : Mem Bool) := names x f x.1.1

open Nested.Seats Finset

def score (x : Front.Data F) (f : Mem Bool) (i : ℕ) :=
  (counts (norm x f) x.1.1).1 i * x.1.2 + (counts (norm x f) x.1.2).1 i * x.1.1

def main (x : Front.Data F) (f : Mem Bool) :=
  x.2.1 (largest (fun _ => true) (fun i => (score x f (x.2.1 i):ℤ)) x.1.1)

def rest (x : Front.Data F) (f : Mem Bool) (h n : ℕ) :=
  #((range n).filter fun i => f i = true ∧ x.2.1 i ≠ h)

def loss (x : Front.Data F) (f : Mem Bool) (h : ℕ) :=
  rest x f h x.1.1*x.1.2 + rest x f h x.1.2*x.1.1

def price (x : Front.Data F) (f : Mem Bool) :=
  x.1.1 + 1 + loss x f (main x f)

theorem normal (x : Front.Data F) (f : Mem Bool) (u : h < x.1.1) (t : n ≤ x.1.1) :
    rest x f h n + freq (norm x f) n h = cells f n := by
  let s := (range n).filter fun i => f i = true
  have g : freq (norm x f) n h = #(s.filter fun i => x.2.1 i = h) := by
    unfold freq
    congr 1
    ext i
    simp only [s,mem_filter,mem_range]
    by_cases b : i < n
    · cases w : f i <;> simp [norm,names,tab,w,b,b.trans_le t,u.ne']
    simp [b]
  have r : rest x f h n = #(s.filter fun i => ¬ x.2.1 i = h) := by
    simp [s,rest,filter_filter]
  rw [g,r,add_comm,card_filter_add_card_filter_not]
  rfl

theorem main_hub (g : Sound x) (f : Mem Bool) (l : 0 < x.1.1) :
    main x f < x.1.1 ∧ x.2.1 (main x f) = main x f := by
  apply g.names
  rcases largest_bound (fun _ => true) (fun i => (score x f (x.2.1 i):ℤ)) x.1.1 with t|t
  · exact t
  omega

theorem least (g : Sound x) (f : Mem Bool) (t : i < x.1.1) :
    loss x f (main x f) ≤ loss x f (x.2.1 i) := by
  have s (h : ℕ) (p : h < x.1.1) :
      loss x f h + score x f h = cells f x.1.1 * x.1.2 + cells f x.1.2 * x.1.1 := by
    rw [loss,score,hist,hist,← normal x f p le_rfl,← normal x f p g.valid]
    ring
  have d := (largest_spec (fun _ => true) (fun j => (score x f (x.2.1 j):ℤ)) x.1.1 i t rfl).2
  have v : score x f (x.2.1 i) ≤ score x f (main x f) := Int.ofNat_le.mp d
  have := s _ (g.names i t).1
  have y := s _ (main_hub g f (Nat.zero_lt_of_lt t)).1
  omega

theorem out (x : Front.Data F) (f : Mem Bool) (h : ℕ) (q : n ≤ x.1.1) :
    outside (names x f h) n h = rest x f h n := by
  unfold outside rest
  congr 1
  ext i
  simp only [mem_filter,mem_range]
  by_cases t : i < n
  · cases a : f i <;> simp [names,tab,t,t.trans_le q,a]
  simp [t]


end NR15.Islet
