import NR15.Tier.TmStart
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

abbrev Board (F : Type) := (Packet F × Grid F) × Mem (Pile F) × ℕ
variable {B : Board F}

def make (b : Vault.Box F) (h : ℕ) : Board F :=
  ((b.1.1,b.2.1.1),Vault.showAll b.1.2,h)

def size (B : Board F) := B.1.1.1.1.1.1.1
def range (B : Board F) := B.1.1.1.1.1.1.2
def pin (B : Board F) := B.1.1.1.1.1.2.1
def price (B : Board F) := B.1.1.1.1.2
def root (B : Board F) := B.1.1.1.2.1
def limit (B : Board F) := B.1.1.1.2.2.1 + 1
def pile (B : Board F) := B.2.1
def hub (B : Board F) := B.2.2
def sourceAt (B : Board F) (i : ℕ) := B.1.2 0 (i+1)
def grid (B : Board F) (i j : ℕ) := B.1.2 (i+1) (j+1)
def black (B : Board F) (i : ℕ) := decide (i < range B)

structure Exact (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool)
    (h : Fin n) (K : Matrix (Fin n) (Fin n) F) (B : Board F) : Prop where
  width : size B = n
  le : range B ≤ n
  chief : hub B = h.val
  paint : ∀ i, black B i.val = color i
  pins : ∀ i : Fin n, pin B i.val = (Wedge.home R i).val
  cost : ∀ i : Fin n, price B i.val = evalAt n x.1.1.1.2 i
  rise : root B = x.1.1.2.1
  time : limit B = leftTime x + 1
  turn : ∀ i : Fin n, winding (pile B i.val) = winding (piles n x i)
  term : ∀ i : Fin n, sourceAt B i.val = D.c i
  body : ∀ i j : Fin n, color i = true → grid B i.val j.val = K i j

theorem exact_make (s : Vault.Stored n (Small.Screen.rows x) lib x)
    (u : Stacked R x P) (z : v.1.1.1 = thin x)
    (p : Depicts (Small.Screen.rows x) K D.c v.1.1.2)
    (c : ∀ i : Fin n, decide (i.val < Small.Screen.rows x) = color i) :
    Exact R x color h K (make (Vault.pack lib v) h.val) := by
  dsimp only [make,Vault.pack]
  rw [z]
  refine ⟨s.size,u.root.data.bound,rfl,c,u.root.data.hub,fun _ => rfl,rfl,rfl,?_,p.source,?_⟩
  · intro i
    have t := (s.good.valid i.val i.isLt).header
    have e : pile (((thin x).1,v.1.1.2),Vault.showAll lib,h.val) i.val =
        Vault.header (Vault.shelf lib) (Vault.stack lib i.val) :=
      tab_in (blankPile F) (fun j => Vault.header (Vault.shelf lib) (Vault.stack lib j)) (i.isLt.trans_eq s.good.size.symm)
    rw [e,winding,winding,t.len]
    change (_, if (x.2 i.val).1 = 0 then _ else _) = (_, if (x.2 i.val).1 = 0 then _ else _)
    split
    · rfl
    next q =>
      exact Prod.ext rfl (congrArg (fun r : Cell F => r.2.2.1)
        (t.top (Nat.pos_of_ne_zero (mt (s.depth i.val).head.mpr q))))
  intro i j l
  exact p.value i j (of_decide_eq_true ((c i).trans l))

end Desk
end NR15.Chamber

