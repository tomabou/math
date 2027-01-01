import FastLDMI.Tier.Maximum.Emit

/-! # The uncapped physical projection after the terminal search -/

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



open Traverse Service Stream Scaling

variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {L : Polar.Change (Axes T I) K}
    {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}
    {q : DTree.Processor K} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {reg : DTree.Registry (name u₀.m)}
    {sel : Finset (Axes T I)}

set_option synthInstance.maxSize 1000

variable [DecidableEq K]

def exchange (g₀ : Kernels) (a : Axis T) (v : Index (Axes T I)) (h : Axes T I)
    (u₀ : Store (Axes T I) K) (t : Finset T) (sel : Finset (Axes T I))
    (σ : Axes T I ≃ Fin m) (X : Traverse.State (Axes T I) K)
    (Z : Matrix (Axes T I) (Axes T I) K) (J : Stream.Jobs (Axes T I) K k) :=
  let φ := marks v J
  let u := DTree.Registry.build v u₀.m id φ.value k
  let e : Inquiry (Axes T I) K := DTree.answer (sparse K g₀) X Z φ.value J k le_rfl
  let B := DTree.Root.cache v u₀
  let j := list a t
  let y := capture j.value u.value v g₀ h (atTerminal I t) sel B.value
    (subcalls e id u.value)
  let z := emit σ t y.value
  (⟨z.value,φ.cost+u.cost+B.cost+j.cost+y.cost+z.cost+steps [
    .read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,
    .read,.read,.jump,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .jump,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (Finset (Fin m)))

private theorem dispatch {n u i j h l y a : ℕ} (s : k ≤ n) (z : ℓ ≤ n)
    (q : 1 ≤ R) (t : m = n)
    (f : i ≤ 8+(11+26*k)*n) (p : u ≤ 200*(ℓ+1)*(n+1)) (b : h ≤ 60*(n+1)^2)
    (g : j ≤ 7+14*d) (w : d ≤ n) (r : l ≤ 110*(m+1)^2)
    (c : (y:ℝ) ≤ R*((2*basic M n+a:ℕ):ℝ)) :
    ((i+u+h+j+y+l+66:ℕ):ℝ) ≤ R*((3*basic M n+a:ℕ):ℝ) := by
  have e : i+u+h+j+l+66 ≤ basic M n := by
    subst m
    have v : (n+1)^2 ≤ (M+1)*(n+1)^2 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    unfold basic
    rw [Nat.mul_assoc]
    nlinarith only [v, Nat.zero_le n,Nat.zero_le (n^2),f,p,b,g,r,w,
      Nat.mul_le_mul_right n s,Nat.mul_le_mul_right (n+1) (Nat.add_le_add_right z 1)]
  have a₀ := (Nat.cast_le (α:=ℝ) |>.mpr e).trans (le_mul_of_one_le_left (by positivity) q)
  push_cast at a₀ c ⊢
  linarith only [a₀,c]

set_option maxHeartbeats 500000 in
theorem exchange_ok (real : MM.Realizes g₀ ε S T' C D)
    (sc : DTree.Online.Scale C D ε (6*(Fintype.card (Axes T I)+1)) M R)
    (s : Seat A c U p w P u₀.toBed L) (r : Reg s.layout.table (axes t sel))
    (a₀ : z.stage k = beginFrom u₀ Y) (l : k ≤ Fintype.card (Axes T I))
    (a : Axis T) (v : Index (Axes T I)) (h : Axes T I) (σ : Axes T I ≃ Fin m)
    (b : z.contact = Route.roots (z.stage 0)) :
    let y := exchange g₀ a v h u₀ t sel σ (z.stage 0) z.contact J
    let n := Fintype.card (Axes T I)
    (Install.Proposal z σ u₀.B t y.value ∧ Informs z σ k (Sectional.pull σ y.value)) ∧
      (y.cost:ℝ) ≤ R*((3*basic M n+allowance M n n
        (portion volume J k id) (portion area J k id):ℕ):ℝ) := by
  let φ := marks v J
  let u := DTree.Registry.build v u₀.m id φ.value k
  let e : Inquiry (Axes T I) K := DTree.answer (sparse K g₀) (z.stage 0) z.contact φ.value J k le_rfl
  let B := tight u₀.q u₀.B
  let y := capture (list a t).value u.value v g₀ h (atTerminal I t) sel B
    (subcalls e id u.value)
  obtain ⟨f,fx⟩ := marks_ok v J
  obtain ⟨h₀,k₀,_⟩ := directory s v a₀ f
  have eng := DTree.sparse_ok (K:=K) real sc
  obtain ⟨p,w⟩ := project real sc s r a₀ l (list a t).value v h h₀ k₀
    (answer_ok eng le_rfl f b σ le_rfl)
  have cost := DTree.Registry.build_work v u₀.m id h f le_rfl
  have z₀ : small (name u₀.m) ≤ Fintype.card (Axes T I) := by unfold small; omega
  obtain ⟨b₀,b₁⟩ := DTree.Root.cache_ok v u₀
  obtain ⟨k,j⟩ := emit_ok σ t y.value
  rw [v.length] at b₁
  have n : m = Fintype.card (Axes T I) := (Fintype.card_fin _).symm.trans (Fintype.card_congr σ).symm
  have i : Fintype.card T ≤ Fintype.card (Axes T I) :=
    Fintype.card_le_of_injective _ Sum.inl_injective
  dsimp only [exchange]
  rw [b₀]
  refine ⟨?_,dispatch l z₀ sc.large n fx cost b₁ (list_cost a t) i j w⟩
  rw [k]
  exact p

end
end FastLDMI.Tier.Maximum
