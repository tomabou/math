import Rank2.OnlineBool.Product
import Rank2.OnlineBool.Digit
import Rank2.OnlinePrime.Loops

/-! A charged schedule sets the number of binary places, then two
Boolean products are run per place. -/
set_option autoImplicit false
namespace Rank2.OnlineBool
open Online OnlineFast Internal.BoolMM
variable {n m k : ℕ}
variable (B : UniformMM.Config) (o : Fin m)

def position (s : Digit n) : EC (atDigit o (multiply B m) s) 8192 256 := by
  have h (a : Digit n) : EC (digit (A:=Layer m n) a) 8192 10 :=
    (digitRun a).mono (by decide) le_rfl
  emit_ec [h,@productEC,@EC.scan]

noncomputable def eachDigit (k : ℕ) (hk : k = digits n) :
    Code (Tagged m n) (Result m) :=
  multiple o (fun i : Fin k × Bool => atDigit o (multiply B m) (Fin.cast hk i.1,i.2))

theorem each_eq (hk : k = digits n) :
    eachDigit B o k hk = Internal.BoolMM.search (n:=n) o (multiply B m) := by subst k; rfl

def eachEC (k : ℕ) (hk : k = digits n) : EC (eachDigit B o k hk) 8192 64 := by
  emit_ec [@position,@EC.scan]

theorem schedule_precise (n x i : ℕ) :
    (climb 2 n i x).work = 16*(climb 2 n i x).val.1+8 := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [climb]
    split
    · rfl
    · simp only [ih, Nat.mul_succ]

theorem search_lower (n : ℕ) : AtLeast (Internal.BoolMM.search (n:=n) o (multiply B m)) (digits n) := by
  unfold Internal.BoolMM.search multiple
  apply AtLeast.weaken (AtLeast.seq (AtLeast.tab _) (AtLeast.none _))
  simp only [Digit,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

def searchEC (hn : 0 < n) :
    EC (Internal.BoolMM.search (n:=n) o (multiply B m)) 8193 66 := by
  have hs : (schedule 2 n).work ≤ listCost 1 (digits n) := by
    have he : (schedule 2 n).work = 16*depth 2 n+8 := schedule_precise n 1 n
    rw [he,depth_eq (by decide) hn]
    exact Listing.base_fee (digits n)
  have hv := schedule_eq 2 n
  rw [depth_eq (by decide) hn] at hv
  exact EC.prepareEq (fun _ => schedule 2 n) hv hs (schedule_peak 2 n)
    (fun y hy => (eachEC B o y.1 (congrArg Prod.fst hy)).adjust (each_eq B o _))
    (search_lower B o n)

end Rank2.OnlineBool

