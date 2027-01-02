import NR15.Flag.JournalFill

/-! A scheduled action cannot depend on a response that will only
be generated later in the traversal. -/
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

def linked (x : Book F) (t : ℕ) (z : Grid F × Mem F) :=
  ∀ i, live x i t → ∀ j < (probes x).1,
    let b := (probes x).2 j
    Lane.delta (record x t).1 (exponent x) 0 (key x t i) (z.1 b) (z.2 b) = step x t i b

def Present (x : Book F) (v : Answers F) (e : Bool) (q : ℕ) :=
  ∀ t < depth x, visit (depth x) e t < q → linked x t (v t)
variable {v : Answers F}

theorem prior (u : q < n) (d : fires n e w q) (p : j < w) :
    w*job n e w q+j < n ∧ visit n e (w*job n e w q+j) ≤ q := by
  let k := job n e w q
  have h : w*k+w ≤ n := complete d
  have g : visit n e q = Dyad.bound e w k := of_decide_eq_true (Bool.and_eq_true_iff.mp d).2
  change w*k+j < n ∧ visit n e (w*k+j) ≤ q
  unfold visit Dyad.bound at *
  split_ifs at * <;> omega

theorem known (g : Present x v e (q+1)) (u : q < depth x)
    (f : j < (probes x).1) :
    extra (fill x v) e q i ((probes x).2 j) = extra x e q i ((probes x).2 j) := by
  apply sum_congr rfl
  intro l _
  simp only [part]
  change (if fires (depth x) e (2^l) q then if Chosen (live x i) (2^l)
    (job (depth x) e (2^l) q) then ∑ a ∈ range (2^l),
      signed e (step (fill x v) (2^l*job (depth x) e (2^l) q+a) i ((probes x).2 j))
    else 0 else 0) = _
  split
  next d =>
    split
    next s =>
      apply sum_congr rfl
      intro a p
      obtain ⟨m,b⟩ := prior u d (mem_range.mp p)
      have y := s.1 _ (show Inside (2^l) (job (depth x) e (2^l) q)
          (2^l*job (depth x) e (2^l) q+a) by
            rw [Inside,Nat.mul_succ]; have := mem_range.mp p; omega)
      exact congrArg (signed e) (g _ m (Nat.lt_succ_of_le b) _ y _ f)
    rfl
  rfl

theorem next (h : Present x v e q) (a : Grid F × Mem F)
    (eq : linked x (visit (depth x) e q) a) :
    Present x (store v (visit (depth x) e q) a) e (q+1) := by
  intro t u y
  by_cases g : t = visit (depth x) e q
  · subst t
    simpa [store] using eq
  have d : visit (depth x) e t ≠ q := by
    intro d
    exact g (d ▸ (visit_visit u).symm)
  simpa [store,g,Ne.symm g] using h _ u (by omega)

end NR15.Flag.Journal
