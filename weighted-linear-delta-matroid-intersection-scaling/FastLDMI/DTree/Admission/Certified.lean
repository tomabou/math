import FastLDMI.DTree.Admission.Profile
import FastLDMI.DTree.Admission.Payment
import FastLDMI.Tier.Panel.Solver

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

/-! # A concrete two-processor panel

The ordinary solver uses the output-sensitive processor throughout
packet release and the incremental runs. The clean one-step solver
uses its balanced dense counterpart. The choice is static in each
algorithm and never depends on knowing a future support.
-/

def panel (K : Type) [Field K] [DecidableEq K] (a : Axis T) (b : Axis I)
    (r : Axis (Axes T I)) (p : 0 < r.len) (fast : MM.Kernels) (M : ℕ) :
    Panel.Solver T I K :=
  ⟨a,b,r,p,fast,M,Root.probe T I K,Root.pick T I (sparse K fast)⟩

def clean (cfg : Panel.Solver T I K) : Panel.Solver T I K :=
  { cfg with pick := Root.pick T I (Rapid.dense K cfg.fast) }

def tariff (cfg : Panel.Solver T I K) (C D ε : ℝ) (N : ℕ) :=
  sparseTax C D ε N cfg.threshold cfg.both.len

def quick (cfg : Panel.Solver T I K) (C D ε : ℝ) (N u : ℕ) :=
  denseTax C D ε N u cfg.both.len

structure Certified (cfg : Panel.Solver T I K) (ε S T' C D : ℝ)
    (N u γ : ℕ) : Prop where
  provision : Provision cfg.both cfg.fast ε S T' C D N cfg.threshold u γ (tariff cfg C D ε N)
  trial : Answers cfg.probe cfg.left cfg.right cfg.both (γ*N^2)
  prove : ∀ policy, Root.Proves cfg.pick cfg.left cfg.right cfg.both policy (tariff cfg C D ε N)
  direct : Solves (clean cfg).pick cfg.left cfg.right cfg.both
    (entire cfg.threshold) (quick cfg C D ε N u)
  fixed : Panel.Fixed (quick cfg C D ε N u) γ N u

theorem certified (K : Type) [Field K] [DecidableEq K]
    (a : Axis T) (b : Axis I) (r : Axis (Axes T I)) (s : Size r.len N M u)
    (real : MM.Realizes g₀ ε S T' C D) (v : price C D ε N ≤ γ) :
    Certified (panel K a b r s.pos g₀ M) ε S T' C D N u γ := by
  refine ⟨⟨s,real,service.trans v,sparse_paid s v⟩,?_,?_,?_,dense_paid s v⟩
  · intro A c U p w P u₀ ξ t
    exact Pulse.Ensures.mono (Root.probe_ok (K:=K) a b r t) (probe_paid s v)
  · intro policy
    exact Root.sparse_picker (K:=K) real (promoted real s) a b r le_rfl policy
  exact Root.Proves.solves (Rapid.picker (K:=K) real (expanded real s) a b r le_rfl (entire M))

namespace Certified
variable (s : Certified cfg ε S T' C D N u γ)
include s

theorem dimension : Size cfg.both.len N cfg.threshold u := s.provision.size

theorem time : 0 < γ := s.provision.rates.positive

theorem space : cfg.left.len + (cfg.right.len + cfg.right.len) + 1 ≤ N := by
  have e : cfg.both.len = cfg.left.len + (cfg.right.len + cfg.right.len) := by
    simp [Axis.length_eq,Axes]
  have t := s.dimension.large
  omega

theorem overhead : γ*N^2 + 256*N ≤ 257 * Service.fee γ N cfg.threshold * cfg.threshold := by
  have t : 0 < N := by have := s.dimension.large; omega
  have h := Nat.le_mul_of_pos_left (N^2) s.time
  have g : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have q : γ*N^2 ≤ Service.fee γ N cfg.threshold * cfg.threshold := by
    calc
      _ = γ*N*N := by ring
      _ ≤ γ*N*cfg.threshold^2 := Nat.mul_le_mul_left _ s.dimension.cover
      _ ≤ _ := by unfold Service.fee; ring_nf; omega
  rw [Nat.mul_assoc 257]
  omega

end Certified

end Admission

end
end FastLDMI.DTree
