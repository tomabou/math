import NR15.Tier.ThPins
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
variable {N : Matrix (Fin n) (Fin n) F} {origin : Cabinet F}
  {pairs : Fin n → Fin n × Fin n}
local notation "pp" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst origin))))

variable {count date : ℕ → ℕ} {u₀ v₀ w₀ : Pile F}
  {i₀ j₀ k₀ r₀ : ℕ}

structure Dates (cards : Fin n → Agenda F) (goal : ℕ) (count date : ℕ → ℕ) : Prop where
  start : count 0 = 0
  alive : ∀ t < goal, Stamp cards t → count (t+1) = count t + 1 ∧ date (count t) = t
  quiet : ∀ t < goal, ¬Stamp cards t → count (t+1) = count t

theorem Dates.mono (v : Dates cards goal count date) (a : t ≤ l) (b : l ≤ goal) :
    count t ≤ count l := by
  induction l,a using Nat.le_induction with
  | base => exact le_rfl
  | succ l m ih =>
    have z := ih (by omega)
    by_cases p : Stamp cards l
    · rw [(v.alive _ b p).1];omega
    rw [v.quiet _ b p];exact z

theorem Dates.past (v : Dates cards goal count date) (b : t ≤ goal)
    (a : i₀ < count t) : date i₀ < t := by
  induction t with
  | zero => rw [v.start] at a;omega
  | succ t ih =>
    by_cases p : Stamp cards t
    · obtain ⟨e,r⟩ := v.alive _ b p
      by_cases l : i₀ = count t
      · rw [l,r];omega
      exact (ih (by omega) (by omega)).trans (Nat.lt_succ_self _)
    rw [v.quiet _ b p] at a
    exact (ih (by omega) a).trans (Nat.lt_succ_self _)

theorem Dates.step (v : Dates cards goal count date)
    (q : t < l) (b : l ≤ goal)
    (a : ∀ j, t < j → j < l → ¬Stamp cards j) :
    count l = count (t+1) := by
  induction l,q using Nat.le_induction with
  | base => rfl
  | succ l m ih =>
    rw [v.quiet _ b (a _ m (by omega))]
    exact ih (by omega) (fun j y z => a _ y (by omega))

theorem Dates.jump (v : Dates cards goal count date)
    (q : Sweep R x color h K σ b t cards) (r : Fire w color h)
    (s₀ : ∀ l, Stamp cards l → Alert cards l)
    (y : t+d < b) (f : t+d ≤ goal) :
    count (t+d) = count (t+1) := by
  apply v.step (Nat.lt_add_of_pos_right w.pos) f
  intro j a l g
  exact q.interior r y _ a l (s₀ _ g)

theorem used_step (u : Moment F) (t : ℕ) :
    used u (t+1) = used u t + payment u t := by
  unfold used payment Petal.signal
  split_ifs <;> simp_all only [zero_add,add_zero] <;> grind

theorem no_stamp (a : ¬Stamp cards t) (c : tracked (cards k) = true) :
    payment (tag (cards k)) t = 0 :=
  ite_eq_right (fun y => a ⟨k,c,.inr y.2⟩)

end NR15.Chamber
