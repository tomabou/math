import FastLDMI.Arms.TJ.Cull.Scan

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

variable {tag : I × I} {z : Option I} {r₀ : Trail.Flags K}
namespace Pay

/-- Write one bit and one field element in each slot. The empty mask and
zero function initialize a fresh region. Values are read after the scan
of all addresses, each of which is explicitly written once. -/
def stamp (f : I → Measured (Bool × K)) :
    List I → Measured (Finset I × (I → K))
  | [] => ⟨(∅,0),steps [.read,.jump,.write,.write]⟩
  | i::t =>
    let z := stamp f t
    let q := f i
    let a := if q.result.1 then insert i z.result.1 else z.result.1.erase i
    ⟨(a, Function.update z.result.2 i q.result.2),z.time+q.time+
      steps [
        .read,.jump,.read,.read,.read,.read,.read,.write,.write,.jump,
        .write,.write]⟩

variable {f : I → Measured (Bool × K)}

theorem stamp_read (f : I → Measured (Bool × K)) (s : List I) (u : i ∈ s) :
    (i ∈ (stamp f s).result.1 ↔ (f i).result.1 = true) ∧
    (stamp f s).result.2 i = (f i).result.2 := by
  induction s with
  | nil => simp at u
  | cons j t ih =>
    rw [stamp]
    by_cases b : i = j
    · subst j
      cases e : (f i).result.1 <;> simp [e]
    have h := ih ((List.mem_cons.mp u).resolve_left b)
    cases e : (f j).result.1 <;> simp [e,b,h]

theorem stamp_time (f : I → Measured (Bool × K)) (s : List I)
    (h : ∀ i, (f i).time ≤ n) : (stamp f s).time ≤ (n+12)*s.length+4 := by
  induction s with
  | nil => simp [stamp,steps]
  | cons j t ih =>
    rw [stamp,List.length_cons,Nat.mul_add]
    change (stamp f t).time+(f j).time+12 ≤ _
    specialize h j
    omega

def table (o : Order I) (f : I → Measured (Bool × K)) (l : List (Label I K)) :
    Measured (Reply I K) :=
  let z := stamp f o.axis.indices
  ⟨⟨l,z.result.1,z.result.2⟩,z.time+steps [.read,.read,.read,.write,.write,.write]⟩

theorem table_spec (o : Order I) (l : List (Label I K)) (s : Finset I) (r : I → K)
    (h : ∀ i, ((f i).result.1 = true ↔ i ∈ s) ∧ (f i).result.2 = r i ∧ (f i).time ≤ n) :
    (table o f l).result = ⟨l,s,r⟩ ∧
    (table o f l).time ≤ (n+12)*Fintype.card I + 10 := by
  have e : (stamp f o.axis.indices).result.1 = s := by
    ext i
    exact (stamp_read f _ (o.axis.contains i)).1.trans (h i).1
  have y : (stamp f o.axis.indices).result.2 = r := by
    ext i
    exact (stamp_read f _ (o.axis.contains i)).2.trans (h i).2.1
  refine ⟨by simp [table,e,y],?_⟩
  change (stamp f o.axis.indices).time+6 ≤ _
  have v := stamp_time f o.axis.indices (fun i => (h i).2.2)
  rw [← o.axis.length_eq]
  change _ ≤ (n+12)*o.axis.indices.length + 10
  omega

end Pay

end Cull

end
end FastLDMI.Arms.TJ
