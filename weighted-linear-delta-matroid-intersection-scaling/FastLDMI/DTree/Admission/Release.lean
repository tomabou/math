import FastLDMI.DTree.Admission.Single

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open MM Tier Tier.Service Tier.Traverse Scaling Arms.Dag
namespace Admission

variable {g₀ : MM.Kernels} {ε S T' C D : ℝ} {n m N M u γ : ℕ} {policy : Policy}

variable {cfg : Panel.Solver T I K} [DecidableEq K]

open Arbor Numeric Pulse Tier.Install Numeric.Dynamic Tier.Flux Tier.Panel
namespace Certified

variable {A A' : LDMI.Mat (Axes T I) K} {α : I → ℤ} {y : Face T I K}
    {f₀ : Tier.Install.Snapshot T I K} {B₀ : Numeric.Tree T V}
    {s₀ : Certified cfg ε S T' C D N u γ}

/-! # Full packet release with the output-sensitive processor -/

variable {cost paid : ℕ}

theorem release_work (s : Certified cfg ε S T' C D N u γ) (U V : Finset I)
    (z : cost+paid ≤ n+Service.fee γ N cfg.threshold * (cfg.threshold*u+flips U V)) :
    64*(cfg.left.len+cfg.right.len+1)+cost ≤ n+70*Service.fee γ N cfg.threshold*N := by
  have h := s.space
  have h₀ : Fintype.card I ≤ N := by rw [← cfg.right.length_eq]; omega
  have p := s.dimension
  have q : cfg.threshold*u+flips U V ≤ 5*N := by
    have y : cfg.threshold*u ≤ 4*N := by
      apply le_trans _ p.height
      rw [pow_two]; exact Nat.mul_le_mul_left _ p.limited
    rw [flips_eq]
    have := (card_le_univ (U ∆ V)).trans h₀
    omega
  have a : 0 < Service.fee γ N cfg.threshold := by
    have := s.time
    have : 0 < N := by omega
    have : 0 < cfg.threshold := by have := p.high; omega
    unfold Service.fee; positivity
  have c := Nat.le_mul_of_pos_left N a
  have u := Nat.mul_le_mul_left (Service.fee γ N cfg.threshold) q
  rw [show Service.fee γ N cfg.threshold * (5*N) =
      5*(Service.fee γ N cfg.threshold*N) by ring] at u
  rw [Nat.mul_assoc 70]
  omega

omit [Fintype V] [DecidableEq V] in
theorem release (s : Certified cfg ε S T' C D N u γ) (a : Actual A α y f₀)
    (v : Numeric.Valid A' α B₀ y) (q : Accounted cfg.threshold γ N cfg.threshold f₀.bank n) :
    (cfg.full α false (display y f₀)).Ensures (Full A α false y f₀)
      (n+70*Service.fee γ N cfg.threshold*N) := by
  have g := s.provision
  obtain ⟨P,M,j,k⟩ := a.forest
  have p := Service.metered g.all (Root.Proves.solves (s.prove (entire cfg.threshold))) a.available j k q (want:=false) (fun x => by contradiction)
  obtain ⟨_,_,u⟩ := p.expense
  exact ⟨result_full a v p,(full_time ..).trans (Certified.release_work s _ _ u)⟩

end Certified

end Admission

end
end FastLDMI.DTree
