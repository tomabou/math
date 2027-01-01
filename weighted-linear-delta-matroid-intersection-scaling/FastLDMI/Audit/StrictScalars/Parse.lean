import FastLDMI.Audit.StrictScalars.Primitive
import FastLDMI.Arms.TJ.Cull.Tables

set_option linter.unusedSectionVars false
set_option maxRecDepth 2800
set_option maxHeartbeats 500000

namespace FastLDMI.Audit.StrictScalars.Cull
open LDMI Arms Arms.Dag Arms.TF Arms.TJ Arms.TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K] {z : K → Bool}

inductive Frame where
  | dispatch | readTag | branch | readPos | readIndex | readCoeff | neg | test
  | div | zero | writeIndex | writeTag | writeCoeff | closePair | jump | ret

/-- The terminal clause consumes its script tag. No other node reads
the leading coefficient of a term as a divisor. -/
def say (z : K → Bool) (j : I) : Term I K → Measured (Record I K)
  | .read _ =>
    ⟨(j,.last 0),([.dispatch,.readTag,.branch,.readPos,.readIndex,.zero,
      .writeIndex,.writeTag,.writeCoeff,.closePair,.jump,.ret] : List Frame).length⟩
  | .mix a _ b _ =>
    let d := -a
    let start : List Frame :=
      [.dispatch,.readTag,.branch,.readCoeff,.readCoeff,.neg,.test,.branch]
    let stop : List Frame := [.writeIndex,.writeTag,.writeCoeff]
    if z d then ⟨(j,.last 0),(start ++ .zero :: stop).length⟩
    else ⟨(j,.last (b / d)),(start ++ .div :: stop).length⟩

theorem say_eq (h : ZeroOracle z) (j : I) (e : Term I K) :
    say z j e = ⟨(j,.last (coeff e)),12⟩ := by
  cases e with
  | read => rfl
  | mix a x b y =>
    simp only [say,coeff]
    split
    · rename_i hz
      rw [(h _).mp hz,div_zero]
      rfl
    rfl

def parseGuard (z : K → Bool) (M : I → Symbol I K) (A : Finset I) (φ : I → I) :
    Script I K → I → ℕ → Measured (Record I K)
  | .say e,j,_ => say z j e
  | .lift _ _ (.say e),j,n =>
    let m := length e
    ⟨(j,.last (if m.result = n then 0 else negB e)),m.time+steps [
      .read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.jump,
      .read,.add,.read,.mul,.write,.write,.write]⟩
  | .fork (.add k (.lift _ _ p)) q,j,n =>
    if k ∈ A then
      match q with
      | .lift _ elem r =>
        let i := φ k
        let yes := z ((M j).r k)
        let e := if yes then decide (i < j) else true
        let w := if yes then Style.pair else Style.temp (negB elem.e)
        let a := parseGuard z M A φ p (if yes then min i j else i) (if yes then 1 else n+2)
        let b := parseGuard z M A φ r a.result.1 (if yes then n else 1)
        ⟨(b.result.1,.branch w e i a.result.2 b.result.2),a.time+b.time+branchCost⟩
      | _ => ⟨(j,.last 0),branchCost⟩
    else
      let a := parseGuard z M A φ q j n
      ⟨(a.result.1,.tap k a.result.2),a.time+tapCost⟩
  | _,j,_ => ⟨(j,.last 0),tapCost⟩

theorem parse_eq (h : ZeroOracle z) (M : I → Symbol I K) (A : Finset I) (φ : I → I)
    (p : Script I K) (j : I) (n : ℕ) :
    parseGuard z M A φ p j n = parse M A φ p j n := by
  fun_induction parseGuard z M A φ p j n
  all_goals try simp_all +zetaDelta [parse,say_eq h,h _]
  all_goals try rfl
  case case5 =>
    rename_i k s x a q j n hk r ih
    cases q <;> simp [parse,hk]

end
end FastLDMI.Audit.StrictScalars.Cull
