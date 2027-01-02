import NR15.Flag.BeamFull
/-! A public call carries the scalar evaluations of an entire
physical surface, in either direction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Beam
open NR53 NR53.Wedge Module NR15.Run NR15.Flag.Ordered
open NR15.Flag.Numerical Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {s : Fin N → ℤ} {i j k : Fin N} {u v : ℤ} {T : Set (Fin N)}
    {A B : Fin N → F} {c : Bool}
    {uid : Fin N → ℕ} {row : Ids}
    {φ : Dual F (Fin N → F)}

variable {n t k₀ m o : ℕ} {D : Mem (Sluice.Entry F)}
    {X Y Z : ℕ → Surface F N} {J : ℕ → Fin N}

open Sluice

def Shows (uid : Fin N → ℕ) (s : Fin N → ℤ) (c : Bool)
    (x : Surface F N) (Ψ : ℕ → Dual F (Fin N → F)) (cols : Ids) (G : Grid F) :=
  ∀ j ∈ Tile.names cols, ∀ i ∈ x.dom, want s c i → G j (uid i) = Ψ j (x.atRow i)

variable {x : Sluice.Job F} {Ψ : ℕ → Dual F (Fin N → F)}
    {cols₀ : Ids} {G : Grid F} {X₀ Y₀ : Surface F N}
theorem Shows.part (a : Shows uid s c Y₀ Ψ cols₀ G) (h : X₀.Agrees Y₀) :
    Shows uid s c X₀ Ψ cols₀ G := by
  intro j t i u w
  rw [a _ t i (h.1 u) w,← (h.2 i u).2]

namespace Window
variable (q : Window s uid c n D Z J o x)
    (law : Law x m) (probes : Set.InjOn (cols x).2 (range (cols x).1))
    (given : Shows uid s c (Z (o+time x 0)) Ψ (cols x) (old x))

include q law probes given
theorem updated : Shows uid s c (Z (o+ending x)) Ψ (cols x) (runAll x).1 := by
  intro j t i u w
  have h : ending x ≤ depth x := by unfold ending;split <;> omega
  have y := (q.rows.covered i).mpr ⟨q.live h ▸ u,w⟩
  rw [Sluice.target law (q.walk given) q.each probes y t,readings,at_uid q.rows.unique]
  rfl

theorem pinned (tags : Set.InjOn (label x) (range (depth x))) (u : t < depth x)
    {j : ℕ} (h : j ∈ Tile.names (cols x)) :
    (runAll x).2 j (label x t) = probe s c (Ψ j) ((Z (o+t)).atRow (J (o+t))) :=
  (Sluice.reading law (q.walk given) q.each probes tags u h).trans (q.pin u j)

end Window
end NR15.Flag.Aux.Beam

