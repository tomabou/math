import FastLDMI.DTree.Admission.Certified
import FastLDMI.Tier.Panel.Single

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

/-! # A clean consumption with a dense projection -/

omit [Fintype V] [DecidableEq V]

theorem decided (s : Certified cfg ε S T' C D N u γ)
    (a : Actual A α y f₀) (v : Numeric.Valid A' α B₀ y) :
    ((clean cfg).ask (display y f₀)).Ensures (fun z => z = true ↔ ¬ y.chart.stopped)
      (6 + γ*N^2) := by
  obtain ⟨P,M,j,_⟩ := a.forest
  obtain ⟨h,paid⟩ := s.trial j
  refine ⟨h.trans (Service.success j (a.exact.change v) a.projects),?_⟩
  have plus {n m : ℕ} (a : n ≤ m) : 2+(2+(2+n)) ≤ 6+m := by omega
  exact plus paid

theorem successful (s : Certified cfg ε S T' C D N u γ) (a : Actual A α y f₀)
    (v : Numeric.Valid A' α B₀ y) (n : Clean f₀) (z : ¬y.chart.stopped) :
    ((clean cfg).full α true (display y f₀)).Ensures (Full A α true y f₀)
      (64*(cfg.left.len+cfg.right.len+1) + fee γ N cfg.threshold * (cfg.threshold*u)) := by
  have g := s.provision
  have t := s.fixed
  obtain ⟨P,L,j,k⟩ := a.forest
  have o := (Service.success j (a.exact.change v) a.projects).mpr z
  obtain ⟨l,d,r₀,i,fTop,u,e,p⟩ := Service.run_spec .dense g.all.scale g.all.window
    s.direct a.available j k (Inventory.Account.free (show EmptyOn f₀.bank All from n))
      (want:=true) (fun _ => o)
  have h : fTop = 0 := by have := e.edges; omega
  rw [h,Nat.zero_sub,Nat.zero_sub] at p
  have y₀ := Panel.bound g.rates g.all.fit e.steps t i e.support
  exact ⟨Panel.full (cfg:=clean cfg) a v u,(full_time (clean cfg) α true y f₀).trans (Nat.add_le_add_left (p.trans y₀) _)⟩

theorem single_time (s : Certified cfg ε S T' C D N u γ) :
    (6+γ*N^2) + 1 + (2 + (64*(cfg.left.len+cfg.right.len+1) +
      Service.fee γ N cfg.threshold * (cfg.threshold*u))) ≤
        257 * Service.fee γ N cfg.threshold * (cfg.threshold*(1+u)) := by
  have p := s.space
  have t := s.overhead
  have e : ∀ b m u : ℕ, 257*b*(m*(1+u)) = 257*b*m+257*(b*(m*u)) := by
    intro b m u; ring
  rw [e]
  omega

theorem single (s : Certified cfg ε S T' C D N u γ) (a : Actual A α y f₀)
    (v : Numeric.Valid A' α B₀ y) (n : Clean f₀) :
    ((clean cfg).single α (display y f₀)).Ensures (Unmarked A α y f₀)
      (257 * Service.fee γ N cfg.threshold * (cfg.threshold*(1+u))) := by
  unfold Solver.single
  apply (Certified.decided s a v).then_le (Certified.single_time s)
  rintro (_|_) goal
  · have t : y.chart.stopped := by by_contra h; exact Bool.false_ne_true (goal.mpr h)
    exact ⟨fallback a n t,by rw [test_time,if_neg (by decide),ref_time]; omega⟩
  have o := Certified.successful s a v n (goal.mp rfl)
  refine ⟨o.1.unmarked,?_⟩
  rw [test_time,if_pos rfl]
  exact Nat.add_le_add_left o.2 2

end Certified

end Admission

end
end FastLDMI.DTree
