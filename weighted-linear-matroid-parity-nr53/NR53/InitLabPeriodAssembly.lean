import NR53.InitLabPeriodJoined

/-! An upper shelf admits any collection of child shelves that realize its stored stars and still point to the same axis names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D d e u r m N t k a b l : ℕ} {x y : Cabinet F} {h g z : Pile F}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
  {b : Fin n}
open Spin Phys.Reader
variable {d : Plate F n} {P Q : FamilyOut F (Fin n)} {h h' : Fin n → Pile F}
  {parts : Fin n → FamilyOut F (Fin n)} {S : Set (Fin n)}

theorem assemble_shelf (o : ∀ i, s i % 2 = 1) (a : 0 < t) (e : j ∈ L)
    (u : ∃ i ∈ L, i ≠ j) (w : ∀ i ∈ L, p i = stretch d.price j (t:ℤ) i)
    (v : d.Inside s j L P) (original : Subtrees d s L d.old d.parts)
    (r : Realizes (stretch d.price j (t:ℤ)) s P (stars F j L))
    (length : ∀ i ∈ L, (h' i).1 = t)
    (points : (revise d h parts).Points h' L) (q : Subtrees d s L h parts) :
    Shelf s p h' j L (assembled d j L parts) :=
  .high (d:=revise d h parts) e u a length w points (assembled_inside v q) q (assembled_place v q e)
    (assembled_real (d:=d) v q original o a r)

end NR53.Branched.Rescan.Period
