import FastLDMI.Coast.Plan
import FastLDMI.Pulse.Sum

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {k₀ n n' n₁ n₂ : ℕ} {v : Axis V}
open Coordinates Dag Scalar


def without (v : Axis V) (s H : Finset V) := do
  let z ← Pulse.mask v fun i => do
    let a ← Pulse.bit s i
    let b ← Pulse.bit H i
    Pulse.test a (fun _ => Pulse.xor b true) (fun _ => Pulse.ref false)
  let b ← Pulse.collect v z
  Pulse.join z b

omit [Fintype V] in
theorem without_eq (v : Axis V) (s H : Finset V) :
    (without v s H).val.1 = s \ H ∧ (without v s H).val.2 = order v (s \ H) ∧
    (without v s H).time ≤ 60*(v.len+1) := by
  let step := fun i => do
    let a ← Pulse.bit s i
    let b ← Pulse.bit H i
    Pulse.test a (fun _ => Pulse.xor b true) (fun _ => Pulse.ref false)
  have e : (Pulse.mask v step).val = s \ H := by
    ext; simp [Pulse.mask_val,Axis.mem_bits,step,Pulse.bit,Pulse.xor,Pulse.test_val]
  have a := Pulse.mask_le v (p := step) (n := 13) (fun i => by
    simp only [step,Pulse.bind_time,Pulse.bit,Pulse.test_time,Pulse.xor,Pulse.ref_time]
    split <;> decide)
  unfold without
  simp only [Pulse.bind_val,Pulse.bind_time,Pulse.join]
  rw [show (Pulse.mask v _).val = s \ H from e]
  unfold step at a
  have b := Pulse.collect_le v (s \ H)
  exact ⟨rfl,Pulse.collect_val _ _,by omega⟩

variable [DecidableEq K]
/-- The splitting of the first output list into L and a singleton
is a traversal, followed by two list copies for concatenation. -/
inductive Prepare (v : Axis V) (k₀ : ℕ) (l r : List V) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H : Finset V) :
    List (Site V K) → Finset V → ℕ → Prop
  | run {L X P N s t i j u} :
      Gale.Run v (p::l) r h B A.zone (pivot v p K).val (L ++ [X]) t i →
      Pour v q B t (B p) P s j →
      DNS.Fresh v q B k₀ s N u →
      Prepare v k₀ l r h q B A p H (L ++ P ++ N) (without v X.zone H).val.1
        ((pivot v p K).time+i+j+u+(without v X.zone H).time+
          TF.emitCost (L ++ [X])+TF.emitCost L+TF.emitCost L+TF.emitCost P+
          steps [.read,.read,.jump,.read,.read,.read,.read,.write,.write,.jump,
            .read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
            .jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write])

theorem Prepare.same (z : Prepare v k₀ l r h q B A p H P t n)
    (y : Prepare v k₀ l r h q B A p H R u n') : P = R ∧ t = u ∧ n = n' := by
  cases z with
  | run a b c =>
    cases y with
    | run x y z =>
      obtain ⟨e,rfl,rfl⟩ := a.same x
      obtain ⟨rfl,rfl⟩ := List.append_singleton_inj.mp e
      obtain ⟨rfl,rfl,rfl⟩ := b.same y
      obtain ⟨rfl,rfl⟩ := c.same z
      exact ⟨rfl,rfl,rfl⟩


end
end FastLDMI.Coast
