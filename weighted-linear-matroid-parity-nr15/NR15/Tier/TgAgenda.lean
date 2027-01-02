import NR15.Tier.TfEdge
import NR15.Tier.SyList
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


/-- A forecast has a local list only for an outside all-white pair.
The other bit records whether the axis has a common-component
watch, which starts immediately on a current arm or upon joining. -/
abbrev Agenda (F : Type) := (Bool × Bool) × (Bool × Forecast F) × Moment F

def localPair (z : Agenda F) := z.1.1
def tracked (z : Agenda F) := z.1.2
def front (z : Agenda F) := z.2.1.1
def diary (z : Agenda F) := z.2.1.2
def tag (z : Agenda F) := z.2.2

def ring (z : Agenda F) (t : ℕ) :=
  localPair z = true ∧ Message (diary z) t ∨
  tracked z = true ∧ Petal.signal (tag z) t

def jam (z : Agenda F) (t : ℕ) := tracked z = true ∧ blocked (tag z) t

def mark (z : Agenda F) (t : ℕ) :=
  tracked z = true ∧ (localPair z = true ∧ (tag z).1 = t ∨ Petal.signal (tag z) t)

def enters (z : Agenda F) (t : ℕ) := tracked z = true ∧ (tag z).1 ≤ t
def attached (z : Agenda F) (t : ℕ) :=
  tracked z = true ∧ (localPair z = false ∨ (tag z).1 < t)

def branch (hand : Bool) (s : State F) := if hand then left s else right s
def chooseAx (hand : Bool) (i j : Fin n) := if hand then i else j

def wish (guard : Bool) (hand : Bool) (s : State F) (a : Arc F)
    (β : ℤ) (γ : F) : Moment F :=
  if guard then
    (time s,true,a.1-time s+(branch hand s).1,probe a.2 (branch hand s).2)
  else
    (time s,false,(branch hand s).1-(β+time s),probe a.2 (branch hand s).2 / γ)

def vacant (F : Type) [Field F] : Agenda F :=
  ((false,false),(false,fun _ => blank F),0,false,0,0)

def fixed (u : Moment F) : Agenda F :=
  ((false,true),(false,fun _ => blank F),u)

def sheet (guard hand : Bool) (y : Forecast F) (a : Arc F)
    (β : ℤ) (γ : F) : Agenda F :=
  ((true,decide ((y 5).2.1.1 = 3)),(hand,y),wish guard hand (y 5).1 a β γ)

def report (σ : Option (Fin n × Fin n)) (hand : Bool) (A : ArrayIn F)
    (o : State F) (b : ℕ) (a : Arc F) (β : ℤ) (γ : F) :=
  sheet σ.isSome hand (file (route A o b) 6) a β γ

theorem wish_time (v : Bool) : (wish v hand s a β γ).1 = time s := by
  unfold wish;split <;> rfl

theorem choose_ax : chooseAx hand i j = i ∨ chooseAx hand i j = j := by
  cases hand <;> simp [chooseAx]

theorem wish_ok (v : color k = false) (e : k ≠ h)
    (r : a.1 = α + time s) (p₀ : (branch hand s).1 = p k)
    (c₀ : probe a.2 (branch hand s).2 = f k) :
    Checks σ color h k p α K f (time s)
      (wish σ.isSome hand s a (p h-time s) (f h)) := by
  have z : wish σ.isSome hand s a (p h-time s) (f h) =
      watch σ color h k p α K f (time s) := by
    cases σ <;> simp [wish,watch,whiteGuard,v,e,factor,Petal.measure,p₀,c₀,r]
  rw [z]
  exact check_now

end NR15.Chamber
