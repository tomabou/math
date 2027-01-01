import FastLDMI.Audit.Outside.Prepare

/-!
# Rebuild solely from the returned matrix

The matrix given to both `Expand` and the next iteration is a single
output of `Prepare`. The final merge passes both results of `concat`
to the caller. Neither direction of the equivalence uses an a priori
validity hypothesis on the matrix.
-/
namespace FastLDMI.Blocking.Tree.Tier.Work.Sharing
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset Arms.Restore
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
    {N m n k b b₁ b₂ t t₁ t₂ : ℕ}
    {θ : MM.Kernels} {B F G : Sq K N} {U R : Finset (Fin N)}
    {pkt : Physical.Packet K N} {s : Latch (Fin N)} {axis : Axis (Fin N)}
    {g : Fin N → Fin N} {Y : Group N K} {xs : List (RequestArm N K)}
    {z z₁ z₂ : Physical N K} {ll rr : List (Group N K)}
open Group

inductive Paid (s : Latch (Fin N)) (axis : Axis (Fin N)) (g : Fin N → Fin N) (θ : MM.Kernels)
    (k : ℕ) (U : Finset (Fin N)) (pkt : Physical.Packet K N) :
    List (RequestArm N K) → Sq K N → ℕ → Physical N K →
      List (Group N K) → Sq K N → ℕ → Physical N K → ℕ → Prop
  | nil {B b z} : Paid s axis g θ k U pkt [] B b z [] B b z rebuildNil
  | cons {a : RequestArm N K} {as₀ B b z M R m ll b₁ z₁ n rr B₂ b₂ z₂ t} :
      Prepare s axis g θ B a.group U pkt ⟨(M,R),m⟩ →
      Expand axis g M k R b z ll b₁ z₁ n →
      Paid s axis g θ k U pkt as₀ M b₁ z₁ rr B₂ b₂ z₂ t →
      Paid s axis g θ k U pkt (a::as₀) B b z (merge ll rr m n t).value B₂ b₂ z₂
        (merge ll rr m n t).cost

theorem replay_iff :
    ReplayJobs s axis g θ k U pkt xs B b z ll F b₁ z₁ t ↔
    Paid s axis g θ k U pkt xs B b z ll F b₁ z₁ t := by
  constructor
  · intro h
    induction h with
    | nil => exact .nil
    | cons i j _ ih => exact .cons (prepare_iff.mpr ⟨rfl,i⟩) j ih
  intro h
  induction h with
  | nil => exact .nil
  | cons i j _ ih =>
    obtain ⟨rfl,p⟩ := prepare_iff.mp i
    exact .cons p j ih

theorem Paid.unique (a : Paid s axis g θ k U pkt xs B b z ll F b₁ z₁ t₁)
    (e : Paid s axis g θ k U pkt xs B b z rr G b₂ z₂ t₂) :
    ll = rr ∧ F = G ∧ b₁ = b₂ ∧ z₁ = z₂ ∧ t₁ = t₂ :=
  (replay_iff.mpr a).same (replay_iff.mpr e)

end
end FastLDMI.Blocking.Tree.Tier.Work.Sharing
