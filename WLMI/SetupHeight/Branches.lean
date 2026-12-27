import WLMI.SetupHeight.Simple

/-!
# Reducing the compiler to one attempt, the wide routine and row reduction

A trial is tested on all inputs and bit strings, including every
rejection branch. No worst-case probability or length hypothesis on
the list of failed trials is needed for the operand estimate.
-/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace WLMI.Setup
open Twin History WeightBits LV WLMI.Uniform Epilogue
variable {r n M e : ℕ} {s : Shape} {R : Resources}

/-- The two goals of one attempt, before any amplification. -/
def trialShape (R : Resources) (h : Domain r n) (hs : ¬ n*r^3 ≤ R.threshold r n) : Shape :=
  let E := Gauss.fast (K:=ℚ) (a:=2) (d:=1) R.q (by decide) h.pos le_rfl le_rfl
  let X := MM.wide (K:=ℚ) R.q h.pos (Dummy.size_ge r n)
  Twin.code (bothGoals E X (book R h (R.enough h hs)) R.q h.pos
    (prime_degree (Epilogue.width R.N n)).1)

def TrialBound (R : Resources) (M e : ℕ) : Prop :=
  ∀ {r n} (h : Domain r n) (hs : ¬ n*r^3 ≤ R.threshold r n)
    (A B : Tab ℚ r n) (w : Fin n → ℚ),
    SafeShape (M * inputBits A B w ^ e) (trialShape R h hs) (inputValue (input A B w))

def WideBound (R : Resources) (M e : ℕ) : Prop :=
  ∀ {r n} (hr : 0 < r) (hn : r ≤ n), r^6 < n →
    ∀ (A B : Tab ℚ r n) (w : Fin n → ℚ),
    SafeShape (M * inputBits A B w ^ e) (Twin.code (Reduce.trial ℚ R.q hr hn))
      (inputValue (input A B w))

private theorem extra (x : ℕ) (h : 0 < x) :
    max (M*x^e) (x^2) ≤ (M+1)*x^(e+2) :=
  max_le (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right h (Nat.le_add_right ..)))
    ((Nat.pow_le_pow_right h (Nat.le_add_left ..)).trans (Nat.le_mul_of_pos_left _ (by omega)))


theorem Route.notTall (hs : Route R r n s) (hr : r ≤ n)
    (ht : TrialBound R M e) (hw : WideBound R M e)
    (A B : Tab ℚ r n) (w : Fin n → ℚ) :
    SafeShape ((M+1)*inputBits A B w^(e+2)) s (inputValue (input A B w)) := by
  have hk : 0 < inputBits A B w := by unfold inputBits; omega
  have hb := extra (M:=M) (e:=e) _ hk
  cases hs with
  | empty => exact safe_empty _ r n
  | easy =>
    intro ξ
    exact (PivotBits.TraceCheck.certain_size A B w _).mono ((le_max_right ..).trans hb)
  | trials h hlarge =>
    let E := Gauss.fast (K:=ℚ) (a:=2) (d:=1) R.q (by decide) h.pos le_rfl le_rfl
    let X := MM.wide (K:=ℚ) R.q h.pos (Dummy.size_ge r n)
    let a := bothGoals E X (book R h (R.enough h hlarge)) R.q h.pos
      (prime_degree (Epilogue.width R.N n)).1
    exact (safe_cutoff (a:=a) A B w (ht h hlarge A B w)
      (multiplier (degree (Epilogue.width R.N n)))).mono hb
  | wide hp hn hv =>
    exact (safe_cutoff (a:=Reduce.trial ℚ R.q hp hn) A B w (hw hp hn hv A B w) 2).mono hb
  | tall _ h => omega

end WLMI.Setup
