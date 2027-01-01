import FastLDMI.Global.Cache.Solvent
import FastLDMI.Global.Finder.Locality

/-! # Uniform auxiliary table implementation for the marked algorithm -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cache
open Polar Arbor Numeric Scaling
noncomputable section
set_option synthInstance.maxSize 1800

variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {V W : Type} [Fintype V] [DecidableEq V]
    {n m i N M R H u a β τ k c b γ δ j : ℕ}
    {F Q : Chart T I K} {X Y : Store (Axes T I) K}
    {L J : Square T I K} {G : Cargo T I K}
    {t : Finset T} {d : Finset I} {α : I → ℤ} {y : Numeric.Face T I K}
    {A : Mat (Axes T I) K} {data : Data T I}




open SizePlan

theorem supplies {ε : ℝ} (q : Arithmetic ε) :
    ∃ γ f g : ℕ → ℕ, Series γ 0 ∧ (∀ n, 0 < n → 0 < γ n) ∧
      Series f ε ∧ Series g ε ∧
      ∀ (K : Type) [Field K] [DecidableEq K] (m i N u : ℕ) (data : Label m i)
        (h : Geometry m i N u data) (C : ℕ),
        Finder.Plate.Available K m i data N (γ N) C →
        ∃ s : Marked.Side (Term m i) (Fin i) K, ∃ e, e ≤ (f N + C)*N*data.M ∧
          Marked.Side.Valid s (Summit.positive q.kernels K m i N u data h) data N
            (largeLimit N) (g N) e := by
  refine ⟨fan,annual q,SizePlan.levy q,fan_series,fun n _ => fan_pos n,
    annual_series q,levy_series q,?_⟩
  intro K _ _ m i N u data h C a
  obtain ⟨p,k,b,w⟩ := a
  refine ⟨(rig q K h).side p,annual q N*N*data.M+k,?_,?_⟩
  · rw [Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add le_rfl b
  exact Rig.valid (solvent q K h) (Summit.local_positive q K h) rfl w le_rfl

end
end FastLDMI.Global.Cache
