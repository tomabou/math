import NR15.Tier.TgView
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


theorem Status.lasted (v : Status R x color h K σ k b t z) : Lasted z := by
  cases v with
  | absent _ _ r | chief _ r => rw [r];simp [Lasted,vacant,localPair]
  | member _ _ _ a => exact a
  | pair a => exact a.history.2

theorem Status.signal (v : Status R x color h K σ k b t z) (u : Fire w color h)
    (y : t+d < b) (p : t < l) (r : l ≤ t+d)
    (a : ring z l) : l = t+d ∧ alarm w := by
  by_cases e : Chamber.enters z t
  · have q := (v.enters u).mp e
    apply ((v.charged e).delay u q.1).bound l p r
    exact (a.resolve_left (fun c => p.not_ge ((v.lasted c.1 l c.2).trans e.2))).2
  cases v with
  | absent _ _ f | chief _ f => rw [f] at a;simp [ring,vacant,tracked,localPair] at a
  | member a _ c => exact (e ⟨c.1,a.first.earlier⟩).elim
  | pair v =>
    have q := mt (v.point u).mp e
    have g := (v.ring u q y p r).mp a
    rw [v.data.point w v.either] at q
    exact ⟨g.1,(v.data.legal u q).2 g.2⟩

theorem Status.side (v : Status R x color h K σ k b t z) (u : Fire w color h)
    (y : t+d < b) (p : White R color k) (r : w.guide.point k ≠ h) :
    ∃ i j A s, (k = i ∨ k = j) ∧ Side R x color h K σ i j A s ∧
      (NR15.Solo.Event A s (mode A s) d → ring z (t+d)) := by
  cases v with
  | absent _ l => exact (l p).elim
  | chief c => exact (r ((congrArg w.guide.point c).trans u.pin)).elim
  | member _ l => exact (r (u.leader l)).elim
  | pair v =>
    exact ⟨_,_,_,_,v.either,v.data,fun e =>
      (v.ring u r y (Nat.lt_add_of_pos_right w.pos) le_rfl).mpr ⟨rfl,e⟩⟩

theorem Status.arm (v : Status R x color h K σ k b t z) (u : Fire w color h)
    (p : k ≠ h) (r : w.guide.point k = h) :
    Arm R x color h K σ k t (tag z) ∧ (Petal.signal (tag z) (t+d) → ring z (t+d)) := by
  have a := (v.enters u).mpr ⟨r,p⟩
  exact ⟨v.charged a,fun q => .inr ⟨a.1,q⟩⟩

end NR15.Chamber
