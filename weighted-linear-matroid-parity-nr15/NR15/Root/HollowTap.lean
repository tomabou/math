import NR15.Root.HollowProject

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
    {owner : I → I} {ρ : I → ℕ}

theorem tap (p : Contacts K Q u y (fun j => Tilt.col W y j.val)) (s : On Q z)
    (r : link K x y = Tilt.col W y i)
    (m : ∀ j : ↥P, d j.val = -mark u z j) (n : i ∉ P) :
    emits K (x+z) ⬝ᵥ y = Tilt.probe W (insert i P) (Function.update (-d) i 1) ⬝ᵥ y := by
  rw [emits_read,add_dotProduct,← link,← link,r,factor p s m,
    probe_read,read_act n,act,sub_eq_add_neg]

theorem tap_miss (b : Brand R V A a c j W K owner ρ U f L e)
    (s₀ : On Q z) (m : ∀ j : ↥P, d j.val = -mark u z j)
    (w : Best R (Pair V A a c) P) (g : DP.Open R V A) (r : Reach R V A a c P i)
    (h : j ∈ P) (d₀ : Project V A a c P i d)
    (t : Weak owner ρ e.2 T) (l : Live owner U T) (n : T ≠ e.2) (y : Flat K T)
    (q : ∀ y, Rad K T y → f ⬝ᵥ y = 0 →
      Contacts K Q u y (fun j => Tilt.col W y j.val) ∧ link K x y = Tilt.col W y i) :
    ¬ Hit K T f (emits K (x+z)) := by
  exact reduce_test (b.residual g w h r d₀ t l n y)
    (fun y a o => tap (q y a o).1 s₀ (q y a o).2 m r.row.2)

end NR15.Root.Hollow
