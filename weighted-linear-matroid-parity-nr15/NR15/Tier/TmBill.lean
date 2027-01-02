import NR15.Tier.TmIndex
import NR15.Tier.TmBuild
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
local notation "seed₀" => initial B (Fin.val i) (Fin.val j)
local notation "rows₀" => list B route₀ (Fin.val i) (Fin.val j)

abbrev Job (F : Type) := (Board F × Index × Route) × ℕ

def sideA (x : Job F) := pin x.1.1 x.2
def sideB (x : Job F) := x.1.2.1.2 (sideA x)

def fromFile (x : Job F) (p : Forecast F) : Row F :=
  let B := x.1.1
  let u := x.1.2.2
  let i := sideA x
  let j := sideB x
  if aside B x.1.2.1 x.2 then
    (sheet u.1 (decide (x.2 = i)) p (send B i j)
      (price B (hub B)) (sourceAt B (hub B)),i,j)
  else (if relevant B x.2 then fixed (timer B u x.2) else vacant F,x.2,x.2)

def clientRows (x : Job F) := list x.1.1 x.1.2.2 (sideA x) (sideB x)

theorem pay_write (a : I → Job F) (q : Budget T)
    (m : ∀ i, ((range (a i).1.1 + 1 : ℕ) : ℝ) ≤ T i) :
    Paid F a (fun i => write (a i).1.1 (a i).1.2.1 (a i).1.2.2 (a i).2) T := by
  have h : Fixed F (fun p : Job F => range p.1.1+1) := by wireStep
  have g : Fixed F (fun _ : Job F => ((0,0,0) : Arc F)) := by wireStep
  have z : Fixed F (fun p : Job F × ℕ => plot p.1.1.1 p.1.1.2.2 (sideA p.1)
      (sideB p.1) p.2) := by wireStep
  have b : Paid F a (fun i => clientRows (a i)) T := (h.paid a q).pair (h.payTab g z a q m)
  have t : Fixed F (fun p : Job F => initial p.1.1 (sideA p) (sideB p)) := by wireStep
  have l : Fixed F (fun p : Job F => limit p.1.1) := by wireStep
  have r := ((b.pair (t.paid a q)).pair (l.paid a q)).seq
    (Solo.pay_file q (B:=fun i => clientRows (a i)) m _ _ 6)
  have w : Fixed F (fun p : Job F × Forecast F => fromFile p.1 p.2) := by wireStep
  exact (Paid.input.pair r).seq (w.paid _ q)

end Desk
end NR15.Chamber

