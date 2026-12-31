import Rank2.Forest.StepCode

/-! From static labels to arithmetic accessors, including the column
replacement operation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I]
    {A : Wire} {x : A K} {g : Gauge K} {t h : ℕ}
    {W : Matrix I Unit K} {V : Matrix Unit I K} {U : Matrix Unit J K}
    {M : Matrix I J K} {m : Bank A I J}
    {F : Data I J K} {R : Input A I J}
    {w : Bank A I Unit} {v : Bank A Unit I} {u : Bank A Unit J}

def inducedCode (L : Labels I J) (u : Bank A Unit J) : Bank A Unit I :=
  fun _ i => (L i).elim (fun j => u () j) (fun _ => .lit false)

def specialCode (i : I) : Bank A Unit I :=
  fun _ j => if j = i then .lit true else .lit false

def avoidCode (v : Bank A Unit I) (i : I) : Bank A Unit I :=
  Bank.sub v (Bank.scale (v () i) (specialCode i))

def vectorCode (m : Bank A I J) (j : J ⊕ I) : Bank A I Unit :=
  fun i _ => j.elim (fun k => m i k) (fun k => specialCode k () i)

def diffCode (m : Bank A I J) (L : Labels I J) (i : I) (j : J ⊕ I) : Bank A I Unit :=
  Bank.sub (vectorCode m j) (vectorCode m (L i))

omit [DecidableEq I] in
theorem induced_ok (L : Labels I J) (hu : Delivers g u x U t h)
    (ht : 1 ≤ t) (hh : 2 ≤ h) :
    Delivers g (inducedCode L u) x (induced L U) t h := by
  intro _ i
  simp only [inducedCode,induced,Matrix.of_apply]
  cases L i
  · exact hu () _
  · exact (Gives.zero g x).weaken ht hh
theorem special_ok (i : I) (x : A K) (g : Gauge K) :
    Delivers g (specialCode i) x (special i) 1 2 := by
  intro _ j
  simp only [specialCode,special,Matrix.of_apply]
  split
  · exact Gives.one g x
  · exact Gives.zero g x

theorem avoid_ok (hv : Delivers g v x V t h) (i : I) :
    Delivers g (avoidCode v i) x (avoid V i) (2*t+3) (2*h+7) :=
  (hv.sub ((special_ok i x g).scale (hv () i))).weaken (by omega) (by omega)

theorem vector_ok (hm : Delivers g m x M t h) (ht : 1 ≤ t) (hh : 2 ≤ h)
    (j : J ⊕ I) : Delivers g (vectorCode m j) x (vector M j) t h := by
  cases j with
  | inl c => exact fun i _ => hm i c
  | inr d =>
    rw [vector_unit]
    exact fun i _ => (special_ok d x g () i).weaken ht hh

theorem diff_ok (hm : Delivers g m x M 14 h) (hh : 2 ≤ h)
    (L : Labels I J) (i : I) (j : J ⊕ I) :
    Delivers g (diffCode m L i j) x (difference M L i j) 40 (2*h+3) :=
  ((vector_ok hm (by decide) hh j).sub (vector_ok hm (by decide) hh (L i))).weaken
    (by decide) (by omega)

variable [Fintype I] [Online.Address I] [Fintype J]

def exchangeCode (m : Bank A I J) (R : Input A I J)
    (L : Labels I J) (i : I) (j : J ⊕ I) :=
  stepCode R (diffCode m L i j) (specialCode i) (fun _ _ => .lit false)

def exchangeH (n h : ℕ) := stepH n (2*h+3)
theorem exchange_meets (hr : Ready g R x F 4 h) (hm : Delivers g m x M 14 h)
    (hh : 2 ≤ h) (i : I) (j : J ⊕ I) :
    Meets ((exchangeCode m R F.labels i j).run (height g) x) (state (exchange M F i j))
      (stepW (Fintype.card I) (Fintype.card J)) (exchangeH (Fintype.card I) h) ∧
    Bounded g (exchangeH (Fintype.card I) h) (exchange M F i j) :=
  step_meets (Function.update F.labels i j) (hr.weaken (by decide) (by omega))
    (diff_ok hm hh F.labels i j)
    ((special_ok i x g).weaken (by decide) (by omega))
    (Delivers.zero.weaken (by decide) (by omega))

theorem stepH_ge (n h : ℕ) : 3*h+5 ≤ stepH n h := by
  unfold stepH reviseH bothH
  omega

theorem exchangeH_ge (n h : ℕ) : h ≤ exchangeH n h :=
  (show h ≤ 3*(2*h+3)+5 by omega).trans (stepH_ge n _)

end Rank2.Forest.Frame.Program
