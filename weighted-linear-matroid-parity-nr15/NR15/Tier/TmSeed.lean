import NR15.Tier.TmPrice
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

def initial (B : Board F) (i j : ℕ) : State F :=
  (0,(price B i,1,0),(price B j,0,1),winding (pile B j))

def send (B : Board F) (i j : ℕ) : Arc F :=
  (root B,sourceAt B i,sourceAt B j)

def relevant (B : Board F) (k : ℕ) :=
  decide (pin B k = hub B) && !(decide (k = hub B))

def plot (B : Board F) (u : Route) (i j a : ℕ) : Arc F :=
  if a = 0 then send B i j
  else if relevant B (a-1) then (price B (a-1),raw B u (a-1) i,raw B u (a-1) j)
  else (0,0,0)

def list (B : Board F) (u : Route) (i j : ℕ) : ArrayIn F :=
  (range B+1,tab (0,0,0) (range B+1) (plot B u i j))

local notation "seed₀" => initial B (Fin.val i) (Fin.val j)
local notation "rows₀" => list B route₀ (Fin.val i) (Fin.val j)

theorem Exact.sender (e : Exact R x color h K B) :
    Read seed₀ i j (send B i.val j.val) az D.c := by
  simp [Read,initial,send,Solo.left,Solo.right,Solo.time,Solo.probe,e.rise,e.term]

theorem Exact.member (e : Exact R x color h K B) (r : Wedge.home R h = h)
    (l : k.val < range B) :
    relevant B k.val = true ↔ localArm rx color h k := by
  have m : color k = true := (e.paint k).symm.trans (decide_eq_true l)
  rw [relevant,Bool.and_eq_true,decide_eq_true_eq,e.same r,e.chief,Bool.not_eq_true',
      decide_eq_false_iff_not,← Fin.ext_iff]
  exact iff_of_eq (by simp only [localArm,m,true_and];rfl)

theorem Exact.raw_eq (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Handle rx color h σ) (r : color k = true)
    (mono : ∃ b, MonoRow color b D.c) :
    raw B route₀ k.val i.val = Petal.offset σ K D.c h k i := by
  rw [raw,e.chief,e.body _ _ r,e.scale_eq m q (.inr r),Petal.offset]
  cases q with
  | direct v =>
    by_cases b : color h = true
    · rw [e.body _ _ b]
    have c : D.c k = 0 := by
      have t : cx h ≠ 0 := v
      have u : D.c h ≠ 0 := by intro z; apply t; simp [eqRow,z]
      obtain ⟨_,a⟩ := mono
      by_contra y
      exact b ((a h u).trans ((a k y).symm.trans r))
    simp [factor,Petal.measure,c]
  | through _ _ _ b => rw [e.body _ _ b]

end Desk
end NR15.Chamber

