import NR15.Tier.TuQuiet
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

namespace Pulse
open NR53.Phys.Uncut
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))

open Stages
variable {boss : Fin n} {shadow : H → Prop}
set_option maxHeartbeats 600000
variable {S₀ : Finset (Fin n)}



theorem Still.strict {v : Look w.peel.hubs (hopBack x) w.peel.parts} (a : Still w S₀) (c : Still v S₀) (l : S₀.card ≤ 2) :
    points v S₀ < points w S₀ := by
  obtain ⟨f,g⟩ := a.same c
  have r (u : Look R x P) : debt u S₀ + debt u S₀ᶜ = u.dueCount :=
    sum_add_sum_compl _ _
  have r' : debt v S₀ + debt v S₀ᶜ = v.dueCount := sum_add_sum_compl _ _
  have r := r w
  have g' := w.fewer v
  have m := c.top
  unfold points
  have := owing_bdd v l
  rcases g'.eq_or_lt with e|e
  · have b := w.strict v e
    change (Fintype.card (Fin n)+1)*v.guide.stage.credit + Pulse.top v <
      (Fintype.card (Fin n)+1)*w.guide.stage.credit + Pulse.top w at b
    rw [Fintype.card_fin] at b
    have k : owing w S₀ + owing w S₀ᶜ = w.guide.stage.credit := sum_add_sum_compl _ _
    have k' : owing v S₀ + owing v S₀ᶜ = v.guide.stage.credit := sum_add_sum_compl _ _
    rcases lt_trichotomy v.guide.stage.credit w.guide.stage.credit with s|s|s
    · omega
    · rw [s] at b;omega
    have z := Nat.mul_le_mul_left (n+1) s
    rw [Nat.mul_succ] at z
    have := a.top
    have : S₀.card ≤ n := by simpa using card_le_univ S₀
    omega
  omega

end Pulse
end NR15.Chamber
