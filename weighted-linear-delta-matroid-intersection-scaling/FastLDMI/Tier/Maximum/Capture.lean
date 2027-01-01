import FastLDMI.Tier.Maximum.Provisional

/-! # From a duplicated table support to one valid reply per child -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Maximum
open Polar Polar.Bundle Arbor DTree DTree.Root DTree.Online MM Arms.Dag
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {E : Matrix T T K} {F : Matrix T V K} {B : Matrix V V K}

variable {n N d M γ k m ℓ H₀ W : ℕ} {u : DTree.Registry g}
    {ε S T' C D R : ℝ} {g₀ : Kernels}



variable [DecidableEq K] {post : DTree.Online.Post g K} {price : DTree.Online.Fee g K}
    {ask : Children g K}

def capture (j : Index T) (u : DTree.Registry g) (v : Index V)
    (g₀ : Kernels) (h : V) (l : T → V) (p : Finset V)
    (B : Matrix V V K) (ask : Children g K) :=
  let x := frame v j l B
  let y := initial u v p
  let q := perform j u v g₀ h y.value x.value.1 x.value.2 B ask
  (⟨q.value,x.cost+y.cost+q.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (Finset V))

private theorem capture_bound {a b c : ℕ} {z : ℝ}
    (r : 1 ≤ R) (x : a ≤ 120*(n+1)^2) (y : b ≤ 100*(n+1)^2)
    (k : (c:ℝ) ≤ R*(basic M n:ℝ)+z) :
    ((a+b+c+32:ℕ):ℝ) ≤ R*((2*basic M n:ℕ):ℝ)+z := by
  have e : a+b+32 ≤ basic M n := by
    unfold basic
    have u : 1 ≤ (n+1)^2 := Nat.succ_le_of_lt (by positivity)
    have d : (n+1)^2 ≤ (M+1)*(n+1)^2 := Nat.le_mul_of_pos_left ((n+1)^2) (Nat.succ_pos M)
    rw [Nat.mul_assoc]
    omega
  have t := (Nat.cast_le (α:=ℝ) |>.mpr e).trans (le_mul_of_one_le_left (by positivity) r)
  push_cast at t ⊢
  linarith only [k,t]

set_option maxHeartbeats 250000 in
theorem capture_ok (real : MM.Realizes g₀ ε S T' C D)
    (sc : DTree.Online.Scale C D ε (6*(Fintype.card V+1)) M R)
    (j : Index T) (u : DTree.Registry g) (v : Index V) (h : V)
    (l : T → V) (p : Finset V) (q : Alt B)
    (c : Reg (Port.copy l (Port.hub u.head) B) (axes univ p))
    (n : Fintype.card T ≤ Fintype.card V)
    (service : ∀ i r, r ≠ 0 → let z := ask i r
      post i z.value ∧ r ⬝ᵥ z.value.ray ≠ 0 ∧ (z.cost:ℝ) ≤ price i z.value) :
    let y := capture j u v g₀ h l p B ask
    ∃ replies, (∀ i, post i (replies i)) ∧
      IsUnit (table u.head (signals replies) (-(B.submatrix l l)) (-(B.submatrix l id)) B).det ∧
      y.value = choices replies ∧
      (y.cost:ℝ) ≤ R*((2*basic M (Fintype.card V):ℕ):ℝ) + ∑ i, price i (replies i) := by
  obtain ⟨x,a⟩ := frame_ok v j l B n
  obtain ⟨z,b⟩ := initial_spec u v p l q c
  obtain ⟨m,o,s,k,t⟩ := perform_ok (post:=post) (price:=price) (ask:=ask)
    real sc j u v h _ (corner_alt l q) q z n (fun i r w _ => service i r w)
  dsimp only [capture]
  rw [x]
  exact ⟨_,o,s,k,capture_bound sc.large a b t⟩

end
end FastLDMI.Tier.Maximum
