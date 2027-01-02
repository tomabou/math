import NR15.Tier.TgStamp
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
local notation "M" => TickMatrix w
local notation "d" => elapsed x

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}

variable {k' : Fin n} {target : Prop}

variable {hand : Bool} {o : State F} {b : ℕ} {a : Arc F}
  {α β : ℤ} {γ : F} {y : Forecast F}

variable {z : Agenda F} {e : ℕ}
local notation "z₀" => report σ hand A o b a β γ

variable {cards : Fin n → Agenda F}

variable {cap goal : ℕ}

/-- Last observable event strictly before the next possible new
black axis and no later than the first blocked arm. -/
structure Choice (cards : Fin n → Agenda F) (cap goal : ℕ) : Prop where
  early : goal < cap
  use : goal = 0 ∨ Alert cards goal
  admit : ∀ l, l < goal → ¬Refusal cards l
  final : ∀ l, goal < l → l < cap → Alert cards l → Refusal cards goal

theorem Sweep.before (v : Sweep R x color h K σ b t cards)
    (c : Choice cards cap goal) (u : Ready w color h)
    (now : t < goal) (y : t+d < b) :
    Fire w color h ∧ t+d ≤ goal := by
  have f : Fire w color h := ⟨u.core,(v.allow u).mpr (c.admit _ now)⟩
  refine ⟨f,le_of_not_gt fun r => ?_⟩
  have a := c.use.resolve_left (by omega)
  exact r.ne (v.predict f y now r.le a).1

theorem Sweep.finish (v : Sweep R x color h K σ b goal cards)
    (c : Choice cards cap goal) (u : Ready w color h)
    (clear : goal+d < cap → Clear w color h)
    (y : goal+d < b) (l : cap ≤ goal+leftTime x) :
    w.guide.point h ≠ h ∨ cap ≤ goal+d := by
  by_cases y₀ : w.guide.point h = h
  · refine .inr (le_of_not_gt fun r => ?_)
    have a := (v.echo ⟨u.core,y₀⟩ y).heard (clear r) (by omega)
    exact (v.allow u).mp y₀ (c.final _ (Nat.lt_add_of_pos_right w.pos) r a)
  exact .inl y₀

theorem Sweep.interior (v : Sweep R x color h K σ b t cards)
    (u : Fire w color h) (y : t+d < b) :
    ∀ j, t < j → j < t+d → ¬Alert cards j :=
  fun _ p q a => q.ne (v.predict u y p q.le a).1

end NR15.Chamber
