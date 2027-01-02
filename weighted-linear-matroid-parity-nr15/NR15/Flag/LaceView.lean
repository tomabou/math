import NR15.Flag.LacePaid
/-! A single semantic interface to the public call. Coordinates
are referred to by persistent names, independently of their
location inside the physical cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {N K : ℕ} {s : Fin N → ℤ} {c : Bool}
    {D : Mem (Sluice.Entry F)} {uid : Fin N → ℕ} {Z : ℕ → Beam.Surface F N}
    {J : ℕ → Fin N} {Ψ : ℕ → Module.Dual F (Fin N → F)} {x : Source F}


def events (D : Mem (Entry F)) : Mem (Event F) := Prod.fst ∘ D
def lowerAt (x : Source F) := if Sluice.back x.1.1 then ending x.1.1 else time x.1.1 0

theorem lower_zero (x : Source F) : lowerAt x = 0 := by
  unfold lowerAt ending time Sluice.move
  split <;> simp_all

structure View (s : Fin N → ℤ) (uid : Fin N → ℕ) (n : ℕ)
    (D : Mem (Entry F)) (Z : ℕ → Beam.Surface F N) (J : ℕ → Fin N)
    (o K r : ℕ) (x : Source F) (Ψ : ℕ → Module.Dual F (Fin N → F)) : Prop where
  window : Beam.Window s uid x.1.2.1 n D Z J o x.1.1
  law : Law x.1.1 K
  given : Beam.Shows uid s x.1.2.1 (Z (o+time x.1.1 0)) Ψ (cols x.1.1) (old x.1.1)
  tags : Set.InjOn (label x.1.1) (range (depth x.1.1))
  size : Rotor.Sized (tape x.1) (config x.1) K r
  sound : Rotor.Sound (tape x.1) r

namespace View
variable (y : View s uid n D Z J o K r x Ψ)
include y

theorem supply :
    Beam.Shows uid s x.1.2.1 (Z o) Ψ (cols x.1.1) (lower (page x)) := by
  have h : Beam.Shows uid s x.1.2.1 (Z (o+lowerAt x)) Ψ (cols x.1.1) (lower (page x)) := by
    unfold lowerAt lower
    change Beam.Shows _ _ _ _ _ _ (if Sluice.back x.1.1 then (runAll x.1.1).1 else old x.1.1)
    split
    · exact y.window.updated y.law y.size.probes y.given
    exact y.given
  rwa [lower_zero,Nat.add_zero] at h

theorem returns :
    Beam.Shows uid s x.1.2.1 (Z (o+ending x.1.1)) Ψ (cols x.1.1) (finalGrid x) := by
  intro j q i p w
  have h : ending x.1.1 ≤ depth x.1.1 := by unfold ending;split <;> omega
  have u := (y.window.rows.covered i).mpr ⟨y.window.live h ▸ p,w⟩
  rw [at_row q u]
  exact y.window.updated y.law y.size.probes y.given j q i p w

theorem pin (h : t < depth x.1.1) (q : j ∈ Tile.names (cols x.1.1)) :
    (page x).2.2 j (label x.1.1 t) =
      Beam.probe s x.1.2.1 (Ψ j) ((Z (o+t)).atRow (J (o+t))) :=
  y.window.pinned y.law y.size.probes y.given y.tags h q

theorem tape_at (t : ℕ) (h : t < depth x.1.1) :
    (make (page x)).1.2 t = reel (events D (o+t)) x.1.2.1 :=
  Crossing.projected (x:=x.1) (fun i p => congrArg Prod.fst (y.window.same i p)) h

variable {P Q : ℕ → Claim F} {S : Set ℕ}

theorem apply (reach : ∀ j ∈ Tile.names (cols x.1.1),
      Pass (events D) o (depth x.1.1) x.1.2.1 x.1.2.2 (Sluice.back x.1.1) S (P j) (Q j))
    (init : ∀ j ∈ Tile.names (cols x.1.1),
      beginAt (Sluice.back x.1.1) (P j) (Q j) (setup (page x) j))
    (q : j ∈ Tile.names (cols x.1.1)) :
    beginAt (Sluice.back x.1.1) (Q j) (P j) (result x j) ∧ hold S (setup (page x) j) (result x j) :=
  traverse (J:=make (page x)) y.tape_at reach init r y.sound y.size j q

end View
end NR15.Flag.Aux.Lace

