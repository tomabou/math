import NR15.Tier.TmWitness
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

theorem pay_index (a : I → Board F) (q : Budget T)
    (b : ∀ i, (size (a i) : ℝ) ≤ T i)
    (t : ∀ i, (range (a i) : ℝ) ≤ T i) :
    Paid F a (fun i => index (a i)) T := by
  have l : Fixed F (@range F) := by change Fixed F (fun B : Board F => range B); wireStep
  have h : Fixed F (@size F) := by change Fixed F (fun B : Board F => size B); wireStep
  have x : Fixed F (fun z : (Board F × ℕ) × Mem Bool =>
      store z.2 (pin z.1.1 z.1.2) true) := by wireStep
  have y : Fixed F (fun z : (Board F × ℕ) × Mem ℕ =>
      if pin z.1.1 z.1.2 = z.1.2 then z.2 else store z.2 (pin z.1.1 z.1.2) z.1.2) := by
    wireStep
  exact (l.payScan (Fixed.bit false).empty x a q t).pair (h.payScan (.empty (.num 0)) y a q b)

theorem pay_route (a : I → Board F × Index) (q : Budget T)
    (b : ∀ i, (size (a i).1 : ℝ) ≤ T i) :
    Paid F a (fun i => route (a i).1 (a i).2) T := by
  have h : Fixed F (fun p : Board F × Index => size p.1) := by wireStep
  have y : Fixed F (fun p : (Board F × Index) × ℕ => witness p.1.1 p.1.2 p.2) := by
    wireStep
  have t := h.argmax y (.int 0) a q b
  have w : Fixed F (fun p : (Board F × Index) × ℕ =>
      (decide (Desk.trim p.1.1 (hub p.1.1) = 0),pin p.1.1 p.2,p.1.2.2 (pin p.1.1 p.2))) := by
    wireStep
  exact (Paid.input.pair t).seq (w.paid _ q)

end Desk
end NR15.Chamber

