import NR15.Tier.ThRay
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


def mountRow (z : Agenda F) (i j k : Fin n) : Fin n → F :=
  if localPair z then ray i j (branch (front z) (peak z)).2 else Skew.axis F k

def entryPrice (z : Agenda F) (base : ℤ) :=
  if localPair z then (branch (front z) (peak z)).1 else base

def armRow (z : Agenda F) (i j k h : Fin n) (t : ℕ) :=
  mountRow z i j k - used (tag z) t • Skew.axis F h

def armPrice (z : Agenda F) (base : ℤ) (t : ℕ) := entryPrice z base + (tag z).1 - t

structure Carried (origin x : Cabinet F) (h i j k : Fin n) (t : ℕ)
    (z : Agenda F) (N : Matrix (Fin n) (Fin n) F) : Prop where
  paid : evalAt n x.1.1.1.2 k = armPrice z (evalAt n origin.1.1.1.2 k) t
  row : N k = armRow z i j k h t

theorem Pairing.carried (v : Pairing R x color h K σ k b t z i j A s)
    (e : enters z t)
    (r₁ : N i = ray i j (left s).2) (r₂ : N j = ray i j (right s).2) :
    Carried origin x h i j k t z N := by
  have u : N k = ray i j (branch (front z) s).2 := by
    rw [v.whereAt]
    cases front z <;> assumption
  have y : used (tag z) t = 0 := (v.entry e) ▸ used_initial _
  constructor
  · rw [armPrice,entryPrice,ite_eq_left v.history.1,v.peak e,v.entry e,add_sub_cancel_right,v.price]
  rw [armRow,y,zero_smul,sub_zero,mountRow,ite_eq_left v.history.1,v.peak e,u]

theorem Carried.next (v : Carried origin x h i j k t z N)
    (r : Arm R x color h K σ k t (tag z))
    (u : Fire w color h) (q : w.guide.point k = h) (y : N h = Skew.axis F h) :
    Carried origin (hopBack x) h i j k (t+d) z (M*N) := by
  constructor
  · rw [u.lower q r.diff,v.paid]
    unfold armPrice
    omega
  rw [shear_row _ _ _ _ (u.axis q),y,v.row,armRow,armRow,(r.delay u q).move,r.paid u q,
    add_smul,← sub_add_eq_sub_sub]

structure Sleeping (origin x : Cabinet F) (k : Fin n)
    (N : Matrix (Fin n) (Fin n) F) : Prop where
  pin : currentPin n x k = currentPin n origin k
  price : evalAt n x.1.1.1.2 k = evalAt n origin.1.1.1.2 k
  still : N k = Skew.axis F k
  piles : Front.piles n x k = Front.piles n origin k

theorem Sleeping.next (v : Sleeping origin x k N) (q : w.res.dark (R.ofAxis k)) :
    Sleeping origin (hopBack x) k (M*N) := by
  obtain ⟨a,b,y,r⟩ := cold_stable (w:=w) q
  refine ⟨?_,y.trans v.price,(move_row M N _ r).trans v.still,b.trans v.piles⟩
  rw [← v.pin,(printed w.next.root.data).1,(printed w.state.root.data).1]
  exact a

end NR15.Chamber
