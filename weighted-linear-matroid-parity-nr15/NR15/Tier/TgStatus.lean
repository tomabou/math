import NR15.Tier.TgReport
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


def Lasted (z : Agenda F) :=
  localPair z = true → ∀ t, Message (diary z) t → t ≤ (tag z).1

structure Pairing (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n))
    (k : Fin n) (b t : ℕ) (z : Agenda F) (i j : Fin n) (A : ArrayIn F) (s : State F) : Prop where
  data : Side R x color h K σ i j A s
  time_eq : time s = t
  seen : ∃ (hand : Bool) (a : Arc F) (o : State F),
    k = chooseAx hand i j ∧ Visit A o b s ∧ Read s i j a x.1.1.2.1 D.c ∧
      z = report σ hand A o b a (evalAt n x.1.1.1.2 h - t) (D.c h)

inductive Status (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n))
    (k : Fin n) (b t : ℕ) (z : Agenda F) : Prop
  | absent (far : ¬ InCore R h k) (dark : ¬ White R color k) (eq : z = vacant F)
  | chief (center : k = h) (eq : z = vacant F)
  | member (arm : Arm R x color h K σ k t (tag z)) (here : InCore R h k)
      (on : attached z t) (past : Lasted z)
  | pair {i j : Fin n} {A : ArrayIn F} {s : State F}
      (couple : Pairing R x color h K σ k b t z i j A s)

theorem Pairing.either (v : Pairing R x color h K σ k b t z i j A s) : k = i ∨ k = j := by
  obtain ⟨hand,_,_,rfl,_⟩ := v.seen
  exact choose_ax

theorem Pairing.white (v : Pairing R x color h K σ k b t z i j A s) : color k = false := by
  rcases v.either with rfl|rfl
  · exact v.data.part.fst
  exact v.data.part.snd

theorem Pairing.far (v : Pairing R x color h K σ k b t z i j A s) : ¬ InCore R h k := by
  rcases v.either with rfl|rfl
  · exact v.data.part.other
  exact v.data.part.other'

theorem Pairing.ne (v : Pairing R x color h K σ k b t z i j A s) : k ≠ h :=
  fun y => v.far (congrArg R.ofAxis y)

theorem Pairing.book (v : Pairing R x color h K σ k b t z i j A s) :
    ∃ o, Visit A o b s ∧ diary z = file (route A o b) 6 := by
  obtain ⟨_,_,o,_,e,_,rfl⟩ := v.seen
  exact ⟨_,e,rfl⟩

end NR15.Chamber
