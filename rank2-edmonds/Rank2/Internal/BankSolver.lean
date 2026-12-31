import Rank2.Internal.BankInput
import Rank2.Assembly.Theorem

/-! Execution on persistent storage, including both conversions at the
ends of the solver. The same input data are used in both runs. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Bank
open Polynomial Pencil Assembly
variable {n p m w : ℕ} {K : Type} [Field K] [DecidableEq K]
  {q : Solver n p m} {P : ℕ[X]} {full : Bool}

def total (n p m w : ℕ) := w+50*(extent n p m)^2

def allowance (n p m w : ℕ) := fee (total n p m w) * total n p m w

def execute (h : K → ℕ) (q : Solver n p m) (a : Data n p m K) : Run (ℕ × Support m) :=
  (setup a).bind fun x => (run h q x).bind extract

theorem execution (h : K → ℕ) (a : Data n p m K) (hw : (q.run h a).work ≤ w) :
    Run.Meets (execute h q a) (q.run h a).val (allowance n p m w) (q.run h a).peak := by
  let N := total n p m w
  have hs : 2+n+p+m+w ≤ N := by unfold N total extent; nlinarith
  have hx := setup_ok a (N := N) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨hr,hv,hb⟩ := sound q h hx.1 (by omega)
  have hz := extract_ok hr
  refine ⟨hz.1,?_,max_le (hx.2.2.trans (Nat.zero_le _))
    (max_le hb (hz.2.2.trans (Nat.zero_le _)))⟩
  have ht := Nat.add_le_add hx.2.1 (Nat.add_le_add hv hz.2.1)
  rw [← Nat.mul_add,← Nat.mul_add] at ht
  apply ht.trans
  apply Nat.mul_le_mul_left
  unfold total setupW tileW extent
  nlinarith

def Solves (full : Bool) (q : Solver n p m) (w : ℕ) (P : ℕ[X]) :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let R := execute (fun _ => 0) q a
    R.val.1 = Pencil.rank a (Support.all m) ∧ R.work ≤ w ∧
      (full = true → Optimal a R.val.2 ∧ Witness a R.val.1 R.val.2)) ∧
  (∀ a : Data n p m ℚ, Returns full a (execute bits q a) w (P.eval (inputLength a)))

theorem solves (hq : Assembly.Works full q w P) :
    Solves full q (allowance n p m w) P := by
  constructor
  · intro K _ _ a
    obtain ⟨hr,hw,ho⟩ := hq.1 K a
    obtain ⟨he,hw',_⟩ := execution _ a hw
    dsimp only
    rw [he]
    exact ⟨hr,hw',ho⟩
  · intro a
    obtain ⟨hr,hw,hb,ho⟩ := hq.2 a
    obtain ⟨he,hw',hb'⟩ := execution _ a hw
    unfold Returns
    rw [he]
    exact ⟨hr,hw',hb'.trans hb,ho⟩

end Rank2.Bank
