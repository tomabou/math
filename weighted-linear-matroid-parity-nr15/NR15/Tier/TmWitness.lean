import NR15.Tier.TmDir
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
local notation "id₀" => Prod.fst (pairs k)
local notation "slot₀" => bookSpine origin (Prod.fst (pairs k)) k h (cards k) count

namespace Desk
open NR53.Phys.Uncut
variable {lib : Vault.Library F}
  {panel : Grid F} {v : NR15.Small.Screen.Dual.View F}
set_option maxHeartbeats 700000
variable {B : Board F} {y₀ : ℕ} {u₁ : ℕ} 
  {I : Type*} {T : I → ℝ}

def Exterior (R : Hubs D H) (color : Fin n → Bool) (h : Fin n) :=
  ∀ k, ¬ InCore R h k → White R color k → ∃ i j, Outer R color h i j ∧ (k = i ∨ k = j)

def aside (B : Board F) (E : Index) (k : ℕ) :=
  !(E.1 (pin B k)) && !(decide (pin B k = hub B))

theorem Exact.same (e : Exact R x color h K B) (r : Wedge.home R h = h) :
    pin B k.val = hub B ↔ InCore R h k := by
  rw [e.pins,e.chief,← Fin.ext_iff]
  simpa [r,InCore] using home_iff R k h

theorem Exact.outer (e : Exact R x color h K B) (r : Wedge.home R h = h) :
    aside B (index B) k.val = true ↔ White R color k ∧ ¬InCore R h k := by
  simp [aside,index,e.white,e.same r]

theorem Outer.white (m : Outer R color h i j) : White R color i := by
  intro k r
  rcases m.only _ r with rfl|rfl
  · exact m.fst
  exact m.snd

theorem Exact.partner (e : Exact R x color h K B) (m : Outer R color h i j)
    (a : k = i ∨ k = j) :
    pin B k.val = i.val ∧ Desk.mate B (pin B k.val) = j.val := by
  have v : Wedge.home R i = i := m.left
  have c : Wedge.home R k = i := by
    rcases a with rfl|rfl
    · exact v
    exact ((home_iff R _ _).mpr m.right).trans v
  rw [e.pins,c,e.mate m]
  exact ⟨rfl,rfl⟩

def trim (B : Board F) (i : ℕ) :=
  if root B + price B i = 0 then sourceAt B i else 0

def crop (B : Board F) (i : ℕ) :=
  if price B (hub B) + price B i = 0 then grid B (hub B) i else 0

def witness (B : Board F) (E : Index) (k : ℕ) :=
  aside B E k && decide (Petal.slope (trim B) (crop B) (pin B k) (E.2 (pin B k)) ≠ 0)

def search (B : Board F) (E : Index) :=
  largest (witness B E) (fun _ => 0) (size B)

abbrev Route := Bool × ℕ × ℕ
def route (B : Board F) (E : Index) : Route :=
  let i := pin B (search B E)
  (decide (trim B (hub B) = 0),i,E.2 i)

def Matches (σ : Option (Fin n × Fin n)) (a : Route) :=
  a.1 = σ.isSome ∧ ∀ i j, σ = some (i,j) → a.2 = (i.val,j.val)

end Desk
end NR15.Chamber

