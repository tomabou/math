import NR53.Paid

/-! State-sensitive uniform iteration and tabulation, including all loop tests. -/
set_option autoImplicit false
namespace NR53
open Finset
variable {I : Type*} {X S Y F : Type} [Field F] [DecidableEq F]
variable {a : I → X} {n : I → ℕ} {s : I → ℕ → S} {T U : I → ℝ}

abbrev Tick (n : I → ℕ) := Σ i : I, Fin (n i)

theorem iterations_real (body : (X × ℕ) × S → S × ℕ) (x : X)
    (state : ℕ → S) (t : ℝ) (n : ℕ)
    (step : ∀ i < n, (body ((x,i),state i)).1 = state (i+1) ∧
      ((body ((x,i),state i)).2 : ℝ) ≤ t) :
    (iterations body x (state 0) n).1 = state n ∧
    ((iterations body x (state 0) n).2 : ℝ) ≤ 1 + n*(t+2) := by
  induction n with
  | zero => simp [iterations]
  | succ n ih =>
    obtain ⟨hx,hb⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨he,ht⟩ := step n (by omega)
    simp only [iterations,hx]
    refine ⟨he,?_⟩
    push_cast
    linarith

theorem Paid.loop (ht : Budget T) (hu : Budget U) (k : ℕ)
    (bound : ∀ i, n i * U i ≤ k * T i)
    (count : Paid F a n T) (init : Paid F a (fun i => s i 0) T)
    (step : Paid F (fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val))
      (fun j => s j.1 (j.2.val+1)) (fun j => U j.1)) :
    Paid F a (fun i => s i (n i)) T := by
  obtain ⟨p,C,hp⟩ := step
  apply (Paid.input.pair count |>.pair init).seq
  refine ⟨.loop p,1+k*(C+2),fun i => ?_⟩
  have h := iterations_real p.run (a i) (s i) (C * U i) (n i)
    (fun j hj => hp ⟨i,⟨j,hj⟩⟩)
  refine ⟨h.1,h.2.trans ?_⟩
  have h2 : 2 ≤ 2 * U i := le_mul_of_one_le_right (by norm_num) (hu _)
  push_cast
  calc
    _ ≤ T i + (n i : ℝ)*(C*U i+2*U i) := by gcongr; exact ht _
    _ = T i + (C+2:ℝ)*(n i * U i) := by ring
    _ ≤ T i + (C+2:ℝ)*(k * T i) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (bound i) (by positivity))
    _ = _ := by ring

theorem Paid.tabulate {base : I → Y} {f : I → ℕ → Y}
    (ht : Budget T) (hu : Budget U) (k : ℕ)
    (bound : ∀ i, n i * U i ≤ k * T i)
    (count : Paid F a n T) (init : Paid F a base T)
    (value : Paid F (fun j : Tick n => (a j.1,j.2.val))
      (fun j => f j.1 j.2.val) (fun j => U j.1)) :
    Paid F a (fun i => tab (base i) (n i) (f i)) T := by
  let s := fun i l => tab (base i) l (f i)
  apply Paid.loop (s := s) ht hu k bound count
  · exact (init.thenFixed Fixed.var.empty ht).congr (by
      intro i; funext j; simp [s])
  · have u : Budget (fun j : Tick n => U j.1) := fun j => hu j.1
    let arg := fun j : Tick n => ((a j.1,j.2.val),s j.1 j.2.val)
    have h := Paid.input (F := F) (a := arg) (T := fun j => U j.1)
    have v := (h.snd.pair h.fst.snd).pair (h.fst.seq value)
    have fix := Fixed.var (F := F) (X := (Mem Y × ℕ) × Y)
    exact (v.thenFixed (fix.fst.fst.put fix.fst.snd fix.snd) u).congr
      (fun j => tab_succ _ _ _)

end NR53
