import NR15.Flag.DyadPrefix

/-! After the local circuit and exceptional slots have been processed,
run exactly the dyadic actions that just became available. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}

abbrev TickIn (F : Type) := (Book F × Bool × ℕ) × ℕ × Grid F
abbrev Turn (F : Type) := (Book F × Bool × ℕ) × Grid F

def jobAt (z : TickIn F) := job (depth z.1.1) z.1.2.1 z.2.1 z.1.2.2
def dueAt (z : TickIn F) := fires (depth z.1.1) z.1.2.1 z.2.1 z.1.2.2
def work (z : TickIn F) : Action F :=
  ((z.1.1,z.2.1,jobAt z),z.1.2.1,z.2.2)
def tick (z : TickIn F) : ℕ × Grid F :=
  (2*z.2.1, if dueAt z then perform (work z) else z.2.2)
def passes (z : Turn F) := scan (1,z.2) (fun _ a => tick (z.1,a))
def limit (x : Book F) := logFactor (depth x)+1
def turn (z : Turn F) := (passes z (limit z.1.1)).2

def extra (x : Book F) (e : Bool) (q i j : ℕ) :=
  ∑ l ∈ range (limit x), part (live x i) (depth x) e (2^l) q
    (fun t => signed e (step x t i j))

theorem rises (z : Turn F) (l : ℕ) : (passes z l).1 = 2^l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change 2*(passes z l).1 = _
    rw [ih,pow_succ']

theorem signed_sum (e : Bool) (s : Finset ℕ) (f : ℕ → F) :
    signed e (∑ t ∈ s, f t) = ∑ t ∈ s, signed e (f t) := by
  cases e <;> simp [signed]

theorem increment (u : Permit x n r c mass) (d : 0 < w) (v : j < (probes x).1) :
    (tick ((x,e,q),w,G)).2 ((probes x).2 j) i =
      G ((probes x).2 j) i +
      part (live x i) (depth x) e w q (fun t => signed e (step x t i ((probes x).2 j))) := by
  simp only [tick,part]
  by_cases h : fires (depth x) e w q
  · rw [ite_eq_left (show dueAt ((x,e,q),w,G) from h),ite_eq_left h]
    simp only [work,jobAt]
    rw [acted u.census d (complete h) v (u.ok _ _ d (complete h))]
    simp only [effect,kept,signed_sum]
  rw [ite_eq_right (show ¬ dueAt ((x,e,q),w,G) from h),ite_eq_right h,add_zero]

end NR15.Flag.Journal
