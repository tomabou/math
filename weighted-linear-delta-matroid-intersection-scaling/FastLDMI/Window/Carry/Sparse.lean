import FastLDMI.Window.Carry.Paid

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

open Queue
variable {flag : Bool} {il : List V} {a₀ p₀ : Slot V K} {slots : List (Slot V K)}

open Session (Live)
variable {s s' : Live V K} {d₀ : MM.Bank} {ε α : ℝ} {N₀ : ℕ}

variable {τ τ' : Ledger V K}

def rev (D : Decision V K) : Decision V K := ⟨D.group,D.mode,-D.row⟩

theorem rev_rate (D : Decision V K) (i : V) : (rev D).rate i = -D.rate i := by
  by_cases e : D.group i = i <;> simp [rev,Decision.rate,e]

theorem rev_back (D : Decision V K) : (rev D).back = D.forward := by
  ext i j
  simp only [Decision.back,Decision.forward,Decision.mix,rev_rate,sub_apply,add_apply,of_apply]
  by_cases e : D.group j = i <;> simp [show (rev D).group j = D.group j from rfl,e]

theorem cancel (c : D.Coherent) (B : Matrix V V K) :
    (rev D).transformed (D.transformed B) = B := by
  have y : D.back * D.forward = 1 := c.inv ▸ Matrix.nonsing_inv_mul D.forward c.unit
  rw [Decision.transformed,Decision.transformed,rev_back,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.transpose_mul,y,transpose_one,Matrix.one_mul,Matrix.mul_assoc,y,Matrix.mul_one]

def lookup (inverse : Bool) (D : Decision V K) (ρ : V → V → Result K) (i j : V) :=
  let r := if inverse then -D.rate i else D.rate i
  let s := if inverse then -D.rate j else D.rate j
  let a := ρ i j
  let b := ρ i (D.group j)
  let t := ρ (D.group i) j
  let z := ρ (D.group i) (D.group j)
  (⟨a.value - s*b.value - r*(t.value-s*z.value),a.cost+b.cost+t.cost+z.cost+steps [
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.jump,.read,.mul,.read,.jump,.read,.mul,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .mul,.mul,.add,.mul,.mul,.add,.mul,.mul,.add,.write]⟩ : Result K)

theorem lookup_ok (inverse : Bool) (D : Decision V K) (a : Motor.Probes ρ X κ) :
    Motor.Probes (lookup inverse D ρ)
      ((if inverse then rev D else D).transformed X) (4*κ+60) := by
  intro i j
  obtain ⟨h,p⟩ := a i j
  obtain ⟨j',q⟩ := a i (D.group j)
  obtain ⟨i',t⟩ := a (D.group i) j
  obtain ⟨w,r⟩ := a (D.group i) (D.group j)
  simp only [lookup,h,i',j',w,steps,List.length_cons,List.length_nil]
  refine ⟨?_,by omega⟩
  cases inverse <;> simp only [Bool.false_eq_true,if_false,if_true,Motion.Code.sparse,rev_rate] <;> rfl

def mask (m : V → V) (ρ : V → V → Result K) (i j : V) :=
  let a := ρ i j
  (⟨if m i = m j then 0 else a.value,a.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.write]⟩ : Result K)

theorem mask_ok (m : V → V) (a : Motor.Probes ρ X κ) :
    Motor.Probes (mask m ρ) (remainder m X) (κ+12) := by
  intro i j
  refine ⟨?_,Nat.add_le_add_right (a i j).2 12⟩
  by_cases t : m i = m j
  · simp [mask,t,remainder_between _ _ _ _ t]
  simp [mask,t,remainder_get t,(a i j).1]

end Carry

end
end FastLDMI.Gliding
