import FastLDMI.Audit.Sites.Restore

/-!
Implement both initializations of the pin table explicitly. Each owner
entry at a local column index is cleared. The other two arrays are
initialized on the list of rows. Unused slots have the fixed default
denotation and need no writes. `enroll` then uses one partner lookup
per row, plus the bit and normal at the current address.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ Arms.TJ.Coat Arms.TJ.Shield
noncomputable section

def clearOwners (V : Type) : ℕ → Measured (ℕ → Option V)
  | 0 => ⟨fun _ => none,steps [.read,.jump]⟩
  | n+1 =>
    let x := clearOwners V n
    ⟨Function.update x.result n none,x.time+steps [.read,.jump,.add,.write]⟩

def clearPins : List V → Measured (Finset V × (V → Option ℕ))
  | [] => ⟨(∅,fun _ => none),steps [.read,.jump]⟩
  | i::l =>
    let x := clearPins l
    ⟨(x.result.1.erase i,Function.update x.result.2 i none),
      x.time+steps [.read,.jump,.read,.jump,.read,.write,.write]⟩

def initialise (n : ℕ) (l : List V) : Measured (Pins V) :=
  let o := clearOwners V n
  let t := clearPins l
  ⟨⟨t.result.1,t.result.2,o.result⟩,o.time+t.time+steps [.write,.write,.write]⟩

theorem clearOwners_exact (V : Type) (n : ℕ) :
    clearOwners V n = ⟨fun _ => none,2+4*n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clearOwners,ih]
    apply congrArg₂ Measured.mk
    · exact Function.update_eq_self _ _
    simp [steps,Nat.mul_succ,Nat.add_assoc]

theorem clearPins_exact (l : List V) : clearPins l = ⟨(∅,fun _ => none),2+7*l.length⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [clearPins,ih]
    apply congrArg₂ Measured.mk
    · exact congrArg₂ Prod.mk (by simp) (Function.update_eq_self _ _)
    simp [steps,Nat.mul_succ,Nat.add_assoc]

theorem initialise_exact (n : ℕ) (l : List V) : initialise n l = blankTable n l := by
  rw [initialise,clearOwners_exact,clearPins_exact,blankTable]
  apply congrArg₂ Measured.mk rfl
  simp only [steps,List.length_cons,List.length_nil]
  have he : TF.emitCost l = 2+5*l.length := by
    induction l <;> simp [TF.emitCost,steps, *]
    omega
  omega

variable [DecidableEq K] {M : Mask V} {bit : V → Bool} {D : Finset V}
    {xs l : List V} {A : Site V K}

def enroll (M : Mask V) (bit : V → Bool) (u : V → V) (A : Site V K)
    (xs : List V) (E : TF.Engine V K) (z : Pins V) : List V → Measured (Pins V)
  | [] => ⟨z,steps [.read,.jump,.read]⟩
  | i::l =>
    let y := enroll M bit u A xs E z l
    let w := M.ask (u i)
    if bit i ∧ ¬w.result ∧ A.normal i = 0 then
      let k := impulseRows xs E i
      ⟨register y.result i k.result,y.time+k.time+(w.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read,.read,.jump,.write,.write,.write,.read,.jump,.read])⟩
    else ⟨y.result,y.time+(w.time+steps [
      .read,.jump,.read,.read,.jump,.read,.read,.jump,.read,.read,
      .jump,.read])⟩

theorem enroll_exact (a : M.Shows A.zone) (b : ∀ i, bit i = true ↔ i ∈ D)
    (p : ∀ i ∈ l, i ∈ A.zone) (u : V → V) (xs : List V) (E : TF.Engine V K)
    (z : Pins V) :
    enroll M bit u A xs E z l = assignRows xs D u A E z l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [enroll,assignRows,ih fun j x => p j (.tail _ x)]
    simp only [a (u i),decide_eq_true_eq,b,p i (.head _),true_and]
    rfl

end
end FastLDMI.Audit.Sites
