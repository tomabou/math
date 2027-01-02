import NR15.Root.HollowExpand

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q : Finset I}
    {f g x y z p : I → F} {i j k : ℕ} {l : I}
    {P R V E D : Finset ℕ} {A C : Columns F} {a b d c : Col F}
    {u : ↥P → I → F} {v : Transit.Probes P V → I → F}


open Tilt
variable {W : ℕ → I → F} {L : Flag.Sequence I F} {e : Flag.Note I F}
    {owner : I → I} {ρ : I → ℕ} {Y X Z : Finset I}

theorem tap_larger (b : Brand R V A a c j W K owner ρ U f L e)
    (s₀ : On Q z) (m : ∀ j : ↥P, d j.val = -mark u z j)
    (w : Best R (Pair V A a c) P) (g : DP.Open R V A) (r : Reach R V A a c P i)
    (h : j ∈ P) (d₀ : Project V A a c P i d)
    (t : Weak owner ρ e.2 T) (l : Live owner U T) (n : T ≠ e.2) (y : Flat K T)
    (a₀ : Expand K X T Y) (f₀ : ∀ k ∈ X, f k = 0)
    (v₀ : ∀ k ∈ X, ∀ j ∈ R, W j k = 0)
    (q : ∀ y, Rad K Y y → f ⬝ᵥ y = 0 →
      Contacts K Q u y (fun j => Tilt.col W y j.val) ∧ link K x y = Tilt.col W y i) :
    ¬ Hit K Y f (emits K (x+z)) := by
  have a₁ := b.residual g w h r d₀ t l n y
  have s : insert i P ⊆ R := insert_subset r.row.1 w.sub
  refine reduce_test (fun p => a₁ (a₀.strong f₀ ?_ p))
    (fun y a o => tap (q y a o).1 s₀ (q y a o).2 m r.row.2)
  intro k p
  rw [Tilt.probe,Finset.sum_apply]
  exact sum_eq_zero fun j d => by rw [Pi.smul_apply,v₀ _ p _ (s d),smul_zero]

end NR15.Root.Hollow
