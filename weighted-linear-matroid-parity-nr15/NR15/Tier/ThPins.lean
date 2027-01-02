import NR15.Tier.ThFlight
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


theorem Pairing.pin (u : Pairing R x color h K σ k b t z i j A s) :
    Wedge.home R k = i := (congrArg R.hub (of_part u.data.part u.either).1).trans u.data.part.left

theorem Flight.pin_eq (v : Flight origin R x color h K σ b t cards pairs N)
    (q : Stacked R x P) (k) :
    Wedge.home R k = newPin (decide (k = h)) h (pairs k).1 (cards k) (currentPin n origin k) t := by
  generalize e : cards k = z
  have a := v.axes k
  rw [e] at a
  cases a with
  | absent f _ y r =>
    have l : k ≠ h := fun p => f (congrArg R.ofAxis p)
    simpa [← (printed q.root.data).1,newPin,y,l,vacant,attached,tracked,localPair] using r.pin
  | chief c => simpa [c,newPin] using v.pin
  | member u l m =>
    rw [newPin,ite_eq_right (mt of_decide_eq_true u.diff),ite_eq_left m]
    exact (congrArg R.hub l).trans v.pin
  | pair u =>
    rw [newPin,ite_eq_right (mt of_decide_eq_true u.ne),ite_eq_right u.notYet,
      ite_eq_left u.history.1,u.pin]

theorem Flight.coeff (v : Flight origin R x color h K σ b t cards pairs N)
    (u : Fire w color h) (e : w.guide.point k = h) :
    w.guide.coeff k = payment (tag (cards k)) t := by
  by_cases r : k = h
  · subst k
    have p : cards h = vacant F := by
      generalize a : cards h = z
      have g := v.sweep.all h
      rw [a] at g
      cases g with
      | absent l => exact (l rfl).elim
      | chief _ y => exact y
      | member q => exact (q.diff rfl).elim
      | pair q => exact (q.ne rfl).elim
    rw [p,Guide.coeff,ite_eq_right (fun f => f.2 u.pin.symm)]
    simp [tag,vacant,payment,Petal.signal,scheduled]
  exact ((v.sweep.all k).arm u r e).1.paid u e

theorem Sweep.stored (v : Sweep R x color h K σ b t cards)
    (u : Fire w color h) (e : w.guide.point k = h) :
    piles n (hopBack x) k =
      if Stamp cards t then
        (piles n x k).add d (Wedge.home R k).val (w.guide.coeff k) x.1.1.1.1 k.val
      else (piles n x k).resize (longer (piles n x k).1 d) := by
  rw [(intact (u.safe e)).2.2,Look.stored,Save.record,u.shared.mpr e,v.record u]
  by_cases y : Save.Fused w.guide (w.guide.toHead h)
  · rw [ite_eq_left y,ite_eq_right (not_not.mpr y)]
  rw [ite_eq_right y,ite_eq_left y,Save.update,ite_eq_left (u.hot e).1]
  rfl

end NR15.Chamber
