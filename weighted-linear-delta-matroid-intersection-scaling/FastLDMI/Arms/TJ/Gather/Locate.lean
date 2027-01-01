import FastLDMI.Arms.TJ.Queue.Fetch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Gather

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K}
    {s D : Finset V} {r : V → K} {j k : V}
    {C : V → V → K} {l : List V}
    {n c b f q : ℕ} {v : Fin n → V → K} {z : Fin n → Finset V}
    {L : List (Band (Fin n) V K)} {N : List (Loom.Block V K)}
    {J : V → Board (Fin n) K} {T : List (Fin n × Fin n)}
    {A : Type} [Fintype A] [LinearOrder A] {π : A → V}
    {H : Fin n → Fin n → K} {S : Finset (Lane.Idx A (Fin n))}
    {a₀ : A} {a : Finset (Fin n)} {axis : Axis A}
    {W : List (Label (Lane.Idx A (Fin n)) K)}
    {o : Order (Lane.Idx A (Fin n))} {mask : ℕ → Bool}
    {F G : TF.Book V K W.length} {e : Fin W.length} {pick : Fin W.length → V}

open Lane Loom Queue

def locate (axis : Axis A) (S : Finset (Idx A (Fin n))) :
    Measured (Option A × Finset (Fin n)) :=
  ⟨(axis.indices.find? (fun i => decide (src i ∈ S)),pull S),
    steps [
      .read,.read,.write,.write,.jump,.read,.write,.write] + axis.len*steps [
      .read,.read,.jump,.read,.jump,.write,.write] +
      n*steps [
      .read,.jump,.read,.read,.jump,.write,.read,.read,.jump,.write,
      .write]⟩

theorem found (axis : Axis A) (a₀ : A) (a : Finset (Fin n)) :
    (locate axis (bundle a₀ a)).result = (some a₀,a) := by
  dsimp only [locate]
  rw [pull_bundle]
  cases e : List.find? _ _ with
  | none =>
    exact (List.find?_eq_none.mp e a₀ (axis.contains a₀) (by simp)).elim
  | some b =>
    have k := List.find?_some e
    have j : b = a₀ := by simpa using k
    rw [j]

def access (axis : Axis A) (S : Finset (Idx A (Fin n)))
    (W : List (Label (Idx A (Fin n)) K)) :=
  TF.emitCost W + (locate axis S).time +
  steps [
      .read,.read,.jump,.read,.read,.jump,.read,.read,.jump,.read,
      .write,.write,.read,.read,.jump,.read,.read,.jump,.write,.write]

theorem access_le (t : W.length = n) :
    access axis S W ≤ 50*(n+1+Fintype.card A) := by
  simp only [access,locate,TF.emitCost_eq,t,
    Axis.length_eq,steps,List.length_cons,List.length_nil]
  omega

end Gather

end
end FastLDMI.Arms.TJ
