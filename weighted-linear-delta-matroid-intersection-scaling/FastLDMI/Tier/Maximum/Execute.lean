import FastLDMI.Tier.Maximum.Layout

/-! # Realizing provisional choices with an arbitrary set of terminals -/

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

def perform (j : Index T) (u : DTree.Registry g) (v : Index V)
    (g₀ : Kernels) (h : V) (z : Heads g) (E : Matrix T T K)
    (F : Matrix T V K) (B : Matrix V V K) (ask : Children g K) :=
  let x := configure j u v
  let y := execute u.labels x.value.1 x.value.2 g₀ u.head z id E F B (g h) univ ask
  let k := assemble v y.value.1.replies
  (⟨k.value,x.cost+y.cost+k.cost+steps
    [.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
      .read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,
      .jump,.read,.write]⟩ : Result (Finset V))

def basic (M n : ℕ) := 1000000*(M+1)*(n+1)^2

private theorem basic_bound {i l t n p k : ℕ} {c : ℝ}
    (r : 1 ≤ R) (z : t ≤ n) (v : i ≤ n) (a : m ≤ 6*(n+1))
    (b : l ≤ 300*(n+1)) (q : k ≤ 12+16*n)
    (h : (p:ℝ) ≤ stageFee R m n M t i + c) :
    ((l+p+k+29 : ℕ):ℝ) ≤ R*(basic M n:ℝ)+c := by
  let x := 4000*(m+1)*(n+m+1+M*(t+i+1))
  have d : x ≤ 4000*(7*(n+1))*(7*(n+1)+M*(2*(n+1))) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
      (Nat.add_le_add (by omega) (Nat.mul_le_mul_left _ (by omega)))
  have e : l+k+29+x ≤ basic M n := by
    unfold basic
    nlinarith [Nat.zero_le (M*n),Nat.zero_le (M*n^2)]
  have w : ((l+k+29:ℕ):ℝ) ≤ R*((l+k+29:ℕ):ℝ) := le_mul_of_one_le_left (by positivity) r
  have y := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr e) (zero_le_one.trans r)
  change (p:ℝ) ≤ R*x+c at h
  push_cast at w y ⊢
  linarith only [w,h,y]

set_option maxHeartbeats 310000 in
theorem perform_ok (real : MM.Realizes g₀ ε S T' C D)
    (sc : DTree.Online.Scale C D ε (6*(Fintype.card V+1)) M R)
    (j : Index T) (u : DTree.Registry g) (v : Index V)
    (h : V) (z : Heads g) (t : Alt E) (q : Alt B)
    (c : IsUnit (table u.head (atoms K z) E F B).det)
    (n : Fintype.card T ≤ Fintype.card V)
    (service : ∀ i, Pays post price ask i (dummy K z i)) :
    let y := perform j u v g₀ h z E F B ask
    ∃ replies, (∀ i, post i (replies i)) ∧ IsUnit (table u.head (signals replies) E F B).det ∧
      y.value = choices replies ∧
      (y.cost:ℝ) ≤ R*(basic M (Fintype.card V):ℝ) + ∑ i, price i (replies i) := by
  let x := configure j u v
  let y := execute u.labels x.value.1 x.value.2 g₀ u.head z id E F B (g h) univ ask
  have a := slots_le j u v n
  have w : agenda (g h) u.head z univ = univ := by simp [agenda]
  obtain ⟨_,_,s,d⟩ := execute_ok (p:=x.value.2) (j:=g h) (w:=univ) (ψ:=id)
    (post:=post) (fee:=price) (ask:=ask) real (sc.smaller real a)
    u.labels x.value.1 t q c (fun i _ p => layout_ok j u v i p) (fun i _ => service i)
  obtain ⟨_,_,_,r⟩ := s.stored
  obtain ⟨k,b⟩ := assemble_ok v y.value.1.replies
  rw [w,card_univ] at d
  rw [v.length] at b
  exact ⟨_,fun i => s.answer i (by rw [w]; apply mem_univ),r.active.ready,k,
    basic_bound sc.large n (labels_le u) a (configure_cost j u v n) b d⟩

end
end FastLDMI.Tier.Maximum
