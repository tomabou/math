import NR15.Tier.TkAdvance
import NR15.Tier.TiContinue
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

open Vault
variable {lib : Library F} {a₀ : ℕ}

theorem Queue.fly (v : Queue origin R x color h K σ b t cards pairs N count date)
    (p : Stacked R x P) (g : Good n a₀ lib origin.2)
    (y : count t ≤ 2*n) (k : Fin n) :
    Valid n (rounds lib+1) (later lib date)
      (Vault.fly (shelf lib) (stack lib k.val) (rounds lib) (cards k)
        (pairs k).1.val k.val h.val (currentPin n origin k).val date t
        (count t) (count (tag (cards k)).1)) (piles n x k) := by
  have l := later_ok (n:=n) lib date
  have w₀ : Valid n (rounds lib) (shelf lib) (stack lib k.val) (piles n origin k) :=
    g.valid k.val k.isLt
  unfold Vault.fly
  split
  next m =>
    have r : InCore R h k := m.elim (fun e => congrArg R.ofAxis (Fin.ext e))
      (fun a => ((v.flight.axes k).status.attached.mp a).1)
    exact addRun_ok w₀ (v.saved _ r) (fun j _ => congrFun (later_here ..) j) y l
  next m =>
    have u := v.flight.axes k
    cases u with
    | absent _ _ f q =>
      rw [q.piles,f]
      exact w₀.later l
    | chief e => exact (m (Or.inl (congrArg Fin.val e))).elim
    | member _ _ a => exact (m (Or.inr a)).elim
    | pair v₀ =>
      rw [ite_eq_left v₀.history.1,v₀.current]
      exact (single_valid (Vault.small ..)).same (v₀.shelf p (v.sums k))

end NR15.Chamber

