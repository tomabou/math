import NR15.Tier.TqActive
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

def Still (w : Look R x P) (S₀ : Finset (Fin n)) :=
  ∀ i ∉ S₀, w.res.dark (R.ofAxis i)

def owing (w : Look R x P) (S₀ : Finset (Fin n)) :=
  ∑ i ∈ S₀, w.guide.stage.owing i
def debt (w : Look R x P) (S₀ : Finset (Fin n)) :=
  ∑ i ∈ S₀, w.debt i
def top (w : Look R x P) := (w.guide.stage.higher (evalAt n x.1.1.1.2)).card
def points (w : Look R x P) (S₀ : Finset (Fin n)) :=
  40 * debt w S₀ + 3 * owing w S₀ + top w


theorem Still.same {v : Look w.peel.hubs (hopBack x) w.peel.parts} (b : Still w S₀) (c : Still v S₀) :
    debt w S₀ᶜ = debt v S₀ᶜ ∧ owing w S₀ᶜ = owing v S₀ᶜ := by
  have l (i) (e : i ∈ S₀ᶜ) : w.guide.stage.level i = 0 ∧ v.guide.stage.level i = 0 ∧
      ¬ w.opening (w.parts.ofAxis i) := by
    have d := (w.guide.cold _).mpr (b i (mem_compl.mp e))
    exact ⟨d,(v.guide.cold _).mpr (c i (mem_compl.mp e)),
      fun u => by have := w.shortening _ u;omega⟩
  constructor
  · apply sum_congr rfl
    intro i h
    obtain ⟨a,b,n⟩ := l i h
    rw [Look.debt,Look.debt,a,b,(intact n).2.2,w.depth _ (by omega)]
  apply sum_congr rfl
  intro i h
  obtain ⟨a,b,n⟩ := l i h
  have r : v.guide.stage.pin i = w.peel.pin i :=
    ite_eq_right (v.res.inactive (c _ (mem_compl.mp h)))
  rw [Stage.owing,Stage.owing,r,(intact n).1,a,b]

theorem owing_bdd (w : Look R x P) (l : S₀.card ≤ 2) : owing w S₀ ≤ 12 := by
  refine (sum_le_sum (g:=fun _ => 6) (fun i _ => ?_)).trans ?_
  · unfold Stage.owing;split_ifs <;> omega
  rw [sum_const,smul_eq_mul];omega

theorem Still.top (a : Still w S₀) : Pulse.top w ≤ S₀.card := by
  apply card_le_card
  intro i h
  exact by_contra fun e => w.res.inactive (a i e)
    ((w.guide.hot _).mp (mem_filter.mp h).2.1)

theorem Still.le (a : Still w S₀) (l : S₀.card ≤ 2)
    (f : ∀ i ∈ S₀, (piles n x i).2.1 ≤ 1) : points w S₀ ≤ 118 := by
  have b : debt w S₀ ≤ 2 := by
    refine (sum_le_sum (g:=fun _ => 1) (fun i g => ?_)).trans ?_
    · unfold Look.debt;split;exact Nat.zero_le _;exact f _ g
    rw [sum_const,smul_eq_mul];omega
  unfold points
  have := a.top
  have := owing_bdd w l
  omega

end Pulse
end NR15.Chamber
