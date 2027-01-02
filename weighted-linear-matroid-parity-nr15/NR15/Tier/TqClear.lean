import NR15.Tier.TqFit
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
variable {d Q : Fin n → ℤ} {α t : ℤ} {η : Fin n → F} {G : Matrix (Fin n) (Fin n) F}

local notation "fog" => NR53.Repair.pending R d t
local notation "tick" => t+(elapsed x:ℤ)

theorem Fit.clear (v : Fit w h fog) (a : w.guide.point h = h)
    (fr : Frame d Q α K η R x t G) (sep : Separated d Q K) (m : Timed d Q α η)
    (guard : ∀ i, shade n x i = true → t < d i → tick < d i) :
    Clear w (shade n x) h := by
  have z : Whole R d t := fr.linked.whole
  have fire : Fire w (shade n x) h := ⟨v.core,a⟩
  have fogged (i k : Fin n) (b : shade n x i = true) (l : R.ofAxis i = R.ofAxis k)
      (e : w.guide.point k ≠ h) : tick < d k ∧ w.res.dark (R.ofAxis k) := by
    have r := v.pending i b (fun g => e (fire.leader (l.symm.trans g)))
    have p := (z.pins i).mp r
    have y := fr.linked i k l p
    rw [← l,← y]
    exact ⟨guard _ b p,v.island.dark w.guide r⟩
  have iso := fr.isolated sep m
  have q := actual_event w fr.price fr.linked fr.contacts
  have l := (q.still iso).1
  rw [fr.source] at q
  have act := ((fr.route.next q (slide_unit w.guide)).control sep m).1
  constructor
  · intro k u e i g
    refine Bool.eq_false_iff.mpr (fun b => ?_)
    have y := (w.guide.cold _).mpr (fogged i k b g e).2
    rw [StepView.marked,Recording.dueNow,y] at u
    simp at u
  · intro k u e i g
    refine Bool.eq_false_iff.mpr (fun b => ?_)
    have y := fogged i k b g e
    have p := act.start m y.1 (by
      rw [← Matrix.mulVec_mulVec,← fr.source,slide_vector]
      exact u.1)
    change α+(t+(elapsed x:ℤ)) < px k + (elapsed x:ℤ)*w.guide.velocity k at p
    have r := u.2.2
    rw [fr.price,mul_add] at r
    omega
  intro k j u e i g
  refine Bool.eq_false_iff.mpr (fun b => ?_)
  have y := fogged i k b g e
  have h₁ : t < d k := lt_of_le_of_lt (by omega) y.1
  have h₂ : d j ≤ t := by
    by_contra! r
    have c := (w.guide.waits _).mpr y.2
    have d₀ := (w.guide.waits _).mpr (v.island.dark w.guide ((z.pins _).mpr r))
    have m := u.2.2.1
    omega
  have p := act.cross (j:=j) sep y.1 (by omega) (by
    rw [← transport_comp,← fr.contacts.pull l k j (by omega) (.inl h₁),slide_contact]
    exact u.2.1)
  change 0 < px k + (elapsed x:ℤ)*w.guide.velocity k +
    (px j + (elapsed x:ℤ)*w.guide.velocity j) at p
  have r := u.2.2.2
  rw [mul_add] at r
  omega

end Pulse
end NR15.Chamber
