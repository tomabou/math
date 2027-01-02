import NR15.Tier.TiCell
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
variable {originPin : ℕ}

/-- One block of pushes. The list of dates is shared by every arm.
Only the first save has a potentially different old pivot. -/
abbrev Spine (F : Type) := (ℕ × ℕ × ℕ) × (ℕ × ℕ × Tot F) × Moment F

namespace Spine
variable {r : Spine F}

def me (r : Spine F) := r.1.1
def hub (r : Spine F) := r.1.2.1
def foot (r : Spine F) := r.1.2.2
def start (r : Spine F) := r.2.1.1
def initial (r : Spine F) := r.2.1.2.1
def base (r : Spine F) := r.2.1.2.2
def watch (r : Spine F) := r.2.2

/-- Current fields at time t with q the first index not yet saved. -/
def length (r : Spine F) (date : ℕ → ℕ) (q t : ℕ) :=
  if q = start r then longer (initial r) (t-(watch r).1) else t - date (q-1)

def oldPin (r : Spine F) (q : ℕ) := if q = start r then foot r else hub r

def totals (r : Spine F) (date : ℕ → ℕ) (q t : ℕ) : Tot F :=
  let l := longer (initial r) (date (start r) - (watch r).1)
  let span := if q = start r then 0 else date (q-1) - date (start r)
  let first := if q = start r then 0 else l
  ((base r).1+first+span,
    (base r).2.1+(if me r = foot r then first else 0)+(if me r = hub r then span else 0),
    (base r).2.2+used (watch r) t)

def row (r : Spine F) (date : ℕ → ℕ) (q : ℕ) : Cell F :=
  let a := length r date q (date q)
  let b := oldPin r q
  let c := payment (watch r) (date q)
  (a,b,c,combine (totals r date q (date q)) (me r) b a c)

theorem earlier (v : Dates cards goal count date)
    (g : t ≤ goal) (p : j₀ < i₀) (l : i₀ < count t) :
    date j₀ < date i₀ := by
  induction t with
  | zero => rw [v.start] at l;omega
  | succ t ih =>
    by_cases a : Stamp cards t
    · obtain ⟨q,y⟩ := v.alive _ g a
      by_cases b : i₀ = count t
      · rw [b,y]
        exact v.past (by omega : t ≤ goal) (by omega)
      exact ih (by omega) (by omega)
    rw [v.quiet _ g a] at l
    exact ih (by omega) l

theorem length_grow (v : Dates cards goal count date) (g : t ≤ goal)
    (l : start r ≤ count t) (q : (watch r).1 ≤ t) :
    length r date (count t) (t+e) = longer (length r date (count t) t) e := by
  rw [length,length]
  by_cases y : count t = start r
  · simp only [y,ite_true,longer]
    split_ifs <;> omega
  have a := v.past g (show count t - 1 < count t by omega)
  rw [ite_eq_right y,ite_eq_right y,longer,ite_eq_right (by omega)]
  omega

end Spine
end NR15.Chamber
