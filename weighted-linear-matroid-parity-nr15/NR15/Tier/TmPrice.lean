import NR15.Tier.TmSearch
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
local notation "id₀" => Prod.fst (pairs k)
local notation "slot₀" => bookSpine origin (Prod.fst (pairs k)) k h (cards k) count

namespace Desk
open NR53.Phys.Uncut
variable {lib : Vault.Library F}
  {panel : Grid F} {v : NR15.Small.Screen.Dual.View F}
set_option maxHeartbeats 700000
variable {B : Board F} {y₀ : ℕ} {u₁ : ℕ} 
  {I : Type*} {T : I → ℝ}
variable {route₀ : Route} {idx : Index}
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))

def rate (B : Board F) (u : Route) (k : ℕ) :=
  if u.1 then Petal.slope (sourceAt B) (grid B k) u.2.1 u.2.2 else sourceAt B k

def scale (B : Board F) (u : Route) (k : ℕ) :=
  if k = hub B then 0 else rate B u k / rate B u (hub B)

def raw (B : Board F) (u : Route) (k i : ℕ) :=
  grid B k i - scale B u k * grid B (hub B) i

def timer (B : Board F) (u : Route) (k : ℕ) : Moment F :=
  if u.1 && !black B k then (0,true,root B + price B k,sourceAt B k)
  else (0,false,price B k - price B (hub B),scale B u k)

theorem Exact.rate_eq (e : Exact R x color h K B) (m : Matches σ route₀)
    (p : σ = none ∨ color k = true) :
    rate B route₀ k.val = measure σ K D.c k := by
  cases σ with
  | none => rw [rate,m.1]; exact e.term _
  | some t =>
    obtain ⟨i,j⟩ := t
    have a := p.resolve_left (by simp)
    simp only [rate,m.1,m.2 _ _ rfl,Option.isSome_some,ite_true,Petal.measure,Petal.slope,
      e.term,e.body _ _ a]

theorem Exact.scale_eq (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Handle rx color h σ) (p : σ = none ∨ color k = true) :
    scale B route₀ k.val = factor σ K D.c h k := by
  have a : σ = none ∨ color h = true := by
    cases q with
    | direct => exact .inl rfl
    | through _ _ _ c => exact .inr c
  simp only [scale,e.chief,Fin.val_inj,e.rate_eq m a,e.rate_eq m p,factor]

theorem Exact.timer_eq (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Handle rx color h σ) (k : Fin n) :
    timer B route₀ k.val = Petal.watch σ color h k px az K D.c 0 := by
  rw [timer,Petal.watch,whiteGuard,e.chief,e.paint,e.rise,e.term,e.cost,e.cost,m.1]
  split
  · rfl
  next m₀ =>
    rw [e.scale_eq m q]
    cases σ <;> simp_all

end Desk
end NR15.Chamber

