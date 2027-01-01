import FastLDMI.Arms.TJ.Cull.Join

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}

/-- Lengths of temporary expressions are recovered by an explicit tree walk.
Only the terminal expression of a private chain is measured. -/
def length : Term I K → Measured ℕ
  | .read _ => ⟨1,steps [.read,.jump,.write]⟩
  | .mix _ x _ y =>
    let a := length x
    let b := length y
    ⟨a.result+b.result+1,a.time+b.time+steps [.read,.jump,.read,.read,.jump,.jump,.add,.add,.write]⟩

theorem measured (e : Term I K) :
    (length e).result = e.size ∧ (length e).time ≤ 9*e.size := by
  induction e with
  | read => exact ⟨rfl,by simp [length,Term.size,steps]⟩
  | mix c x d y ih kh =>
    simp only [length,Term.size,ih.1,kh.1,steps,List.length_cons,List.length_nil]
    exact ⟨trivial,by omega⟩

def negB : Term I K → K
  | .mix _ _ b _ => -b
  | .read _ => 0

def coeff : Term I K → K
  | .mix a _ b _ => b / (-a)
  | .read _ => 0

abbrev Record (I K : Type) := I × Trail I K

def tapCost := steps [
    .read,.jump,.read,.jump,.read,.read,.read,.read,.add,.read,
    .read,.read,.jump,.read,.read,.read,.jump,.write,.write,.read]

def branchCost := steps [
    .read,.jump,.read,.jump,.read,.read,.read,.jump,.read,.jump,
    .read,.read,.read,.mul,.read,.read,.jump,.read,.read,.read,
    .add,.read,.read,.read,.jump,.read,.read,.read,.jump,.write,
    .write,.read,.read,.read,.write,.write,.write,.write,.write,.write]

def parse (M : I → Symbol I K) (A : Finset I) (φ : I → I) :
    Script I K → I → ℕ → Measured (Record I K)
  | .say e,j,_ => ⟨(j,.last (coeff e)),steps [
      .read,.jump,.read,.jump,.read,.read,.read,.mul,.mul,.write,
      .write,.write]⟩
  | .lift _ _ (.say e),j,n =>
    let m := length e
    ⟨(j,.last (if m.result = n then 0 else negB e)),m.time+steps [
      .read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.jump,
      .read,.add,.read,.mul,.write,.write,.write]⟩
  | .fork (.add k (.lift _ _ p)) q,j,n =>
    if k ∈ A then
      match q with
      | .lift _ z r =>
        let i := φ k
        let yes := (M j).r k = 0
        let e := if yes then decide (i < j) else true
        let w := if yes then Style.pair else Style.temp (negB z.e)
        let a := parse M A φ p (if yes then min i j else i) (if yes then 1 else n+2)
        let b := parse M A φ r a.result.1 (if yes then n else 1)
        ⟨(b.result.1,.branch w e i a.result.2 b.result.2),a.time+b.time+branchCost⟩
      | _ => ⟨(j,.last 0),branchCost⟩
    else
      let a := parse M A φ q j n
      ⟨(a.result.1,.tap k a.result.2),a.time+tapCost⟩
  | _,j,_ => ⟨(j,.last 0),tapCost⟩

end Cull

end
end FastLDMI.Arms.TJ
