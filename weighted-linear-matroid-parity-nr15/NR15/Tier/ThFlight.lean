import NR15.Tier.ThWing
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


structure Flight (origin : Cabinet F) (R : Hubs D H) (x : Cabinet F)
    (color : Fin n → Bool) (h : Fin n) (K : Matrix (Fin n) (Fin n) F)
    (σ : Option (Fin n × Fin n)) (b t : ℕ) (cards : Fin n → Agenda F)
    (pairs : Fin n → Fin n × Fin n) (N : Matrix (Fin n) (Fin n) F) : Prop where
  ground : Ground R x color h K σ
  row : N h = Skew.axis F h
  pin : Wedge.home R h = h
  rise : evalAt n x.1.1.1.2 h = evalAt n origin.1.1.1.2 h + t
  axes : ∀ k, Wing origin R x color h K σ k b t (cards k) (pairs k).1 (pairs k).2 N

theorem Flight.sweep (v : Flight origin R x color h K σ b t cards pairs N) :
    Sweep R x color h K σ b t cards :=
  ⟨v.ground,fun k => (v.axes k).status⟩

theorem Flight.next (v : Flight origin R x color h K σ b t cards pairs N)
    (u : Fire w color h) (g : Ground ry (hopBack x) color h (twist M K) σ) (y : t+d < b) :
    Flight origin ry (hopBack x) color h (twist M K) σ b (t+d) cards pairs (M*N) := by
  refine ⟨g,(move_row _ _ _ u.boss).trans v.row,u.post u.pin,?_,
    fun k => (v.axes _).next u g y v.row⟩
  rw [u.wage,v.rise,Nat.cast_add,add_assoc]

def newPrice (chief : Bool) (z : Agenda F) (base : ℤ) (t : ℕ) :=
  if chief then base + t
  else if attached z t then armPrice z base t
  else if localPair z then (branch (front z) (currentState z t)).1
  else base

def newRow (h k : Fin n) (z : Agenda F) (i j : Fin n) (t : ℕ) :=
  if attached z t then armRow z i j k h t
  else if localPair z then ray i j (branch (front z) (currentState z t)).2
  else Skew.axis F k

def newPin (chief : Bool) (h i : Fin n) (z : Agenda F) (old : Fin n) (t : ℕ) :=
  if chief then h else if attached z t then h else if localPair z then i else old

theorem Flight.price (v : Flight origin R x color h K σ b t cards pairs N) (k) :
    px k = newPrice (decide (k = h)) (cards k) (pp k) t := by
  generalize e : cards k = z
  have a := v.axes k
  rw [e] at a
  cases a with
  | absent f _ y r =>
    have l : k ≠ h := fun p => f (congrArg R.ofAxis p)
    simpa [newPrice,y,l,vacant,attached,tracked,localPair] using r.price
  | chief q => simpa [newPrice,q] using v.rise
  | member u _ m _ l => simpa only [newPrice,ite_eq_right (mt of_decide_eq_true u.diff),ite_eq_left m] using l.paid
  | pair u =>
    rw [newPrice,ite_eq_right (mt of_decide_eq_true u.ne),ite_eq_right u.notYet,
      ite_eq_left u.history.1,u.current,u.price]

theorem Flight.row_eq (v : Flight origin R x color h K σ b t cards pairs N) (k) :
    N k = newRow h k (cards k) (pairs k).1 (pairs k).2 t := by
  generalize e : cards k = z
  have a := v.axes k
  rw [e] at a
  cases a with
  | absent _ _ y r => simpa [newRow,y,vacant,attached,tracked,localPair] using r.still
  | chief q r => simpa [newRow,r,q,vacant,attached,tracked,localPair] using v.row
  | member _ _ m _ l => rw [newRow,ite_eq_left m,l.row]
  | pair u r₁ r₂ =>
    rw [newRow,ite_eq_right u.notYet,ite_eq_left u.history.1,u.current]
    conv_lhs => rw [u.whereAt]
    cases front z <;> assumption

end NR15.Chamber
