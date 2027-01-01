import FastLDMI.DTree.Toll

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V} {o : W}
    {J : Stream.Jobs V K k} {σ : V ≃ Fin m} {z : Route.Locus policy J}
    {x : Traverse.State V K} {D L : Finset V} {α : Fin k} {t : ℕ}

/-! # Identifying the exact width and area redeemed from the inventory -/

omit [Field K] in
theorem sum_total (J : Stream.Jobs V K k) (f : Traverse.Entry V K → ℕ)
    (u : ℕ) (d : u ≤ k) :
    portion f J u id = ∑ i : Fin u, f (J (Fin.castLE d i)) := by
  induction u with
  | zero => simp [portion_zero]
  | succ u ih =>
    let α : Fin k := ⟨u,d⟩
    rw [portion_up _ α Function.injective_id (h:=(J α).item.hub) rfl,
      Fin.sum_univ_castSucc,ih (Nat.le_of_succ_le d)]
    rfl

omit [Field K] in
theorem ledger (J : Stream.Jobs V K k) (f : Traverse.Entry V K → ℕ) :
    portion f J k id = ∑ i, f (J i) := by
  rw [sum_total J f k le_rfl]
  rfl

omit [Field K] [DecidableEq V] in
theorem volume_le (u : Traverse.Entry V K) : volume u ≤ u.charge.1 := by
  unfold Traverse.Entry.charge volume
  cases u.frame <;> simp

theorem dimensions {r : Axis V} {u : Store V K} {Y : Bin V K} {a b l d : ℕ}
    {j : Stream.Report V K r.len} (out : Stream.Output r policy u Y a b x j l d) :
    j.tape.length ≤ Fintype.card V ∧
      portion volume j.events j.tape.length id ≤ a-l ∧
      portion area j.events j.tape.length id = b-d := by
  obtain ⟨p,q⟩ := out.walk.paid
  have n := out.walk.length.trans (Unroll.count_le _)
  rw [ledger,ledger]
  refine ⟨by omega,?_,?_⟩
  · refine (sum_le_sum (fun i _ => volume_le (j.events i))).trans ?_
    rw [out.records,Stream.sum_get j.tape (fun s => s.charge.1)]
    omega
  rw [out.records,Stream.sum_get j.tape area]
  unfold area
  omega

end Root

end
end FastLDMI.DTree
