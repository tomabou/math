import NR15.Tier.TiSide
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


structure Stock (origin : Cabinet F) (h : Fin n) (cards : Fin n → Agenda F) : Prop where
  leader : currentPin n origin h = h
  root : cards h = vacant F
  retained : ∀ k, tracked (cards k) = true → localPair (cards k) = false →
    currentPin n origin k = h ∧ (tag (cards k)).1 = 0
  marked : ∀ j, Stamp cards j → Alert cards j

structure Queue (origin : Cabinet F) (R : Hubs D H) (x : Cabinet F)
    (color : Fin n → Bool) (h : Fin n) (K : Matrix (Fin n) (Fin n) F)
    (σ : Option (Fin n × Fin n)) (b t : ℕ) (cards : Fin n → Agenda F)
    (pairs : Fin n → Fin n × Fin n) (N : Matrix (Fin n) (Fin n) F)
    (count date : ℕ → ℕ) : Prop where
  flight : Flight origin R x color h K σ b t cards pairs N
  stock : Stock origin h cards
  sums : ∀ k : Fin n, Pile.Sums k.val (piles n x k)
  saved : ∀ k, InCore R h k → Recorded origin x (pairs k).1 k h (cards k) count date t

theorem entered_pair (v : Wing origin R x color h K σ k b t z i j N)
    (a : Fire w color h) (e : w.guide.point k = h) (r : ¬InCore R h k) :
    ∃ A s, Pairing R x color h K σ k b t z i j A s ∧ enters z t := by
  cases v with
  | absent l₀ l => exact (cold_far a (cold a l₀ l) e).elim
  | chief c => exact (r (congrArg R.ofAxis c)).elim
  | member _ r₀ => contradiction
  | pair u => exact ⟨_,_,u,(u.point a).mp e⟩

theorem Queue.started (v : Queue origin R x color h K σ b t cards pairs N count date)
    (a : Fire w color h) (e : w.guide.point k = h) :
    Recorded origin x id₀ k h (cards k) count date t := by
  by_cases m : InCore R h k
  · exact v.saved _ m
  obtain ⟨_,_,u,y⟩ := entered_pair (v.flight.axes _) a e m
  exact u.recorded w.state (v.sums k) y

theorem split_first (s : Stock origin h cards) (y : Dates cards goal count date)
    (v : attached (cards k) t) (b : t ≤ goal)
    (r : count t = count (tag (cards k)).1) :
    entryPin (cards k) i₀ (currentPin n origin k).val = h.val := by
  by_cases a : localPair (cards k) = true
  · have e := v.2.resolve_left (by rw [a];decide)
    have q : Stamp cards (tag (cards k)).1 := ⟨k,v.1,.inl ⟨a,rfl⟩⟩
    have u := y.mono e b
    rw [(y.alive _ (e.trans_le b) q).1] at u
    omega
  have m := (s.retained k v.1 (Bool.eq_false_iff.mpr a)).1
  rw [entryPin,ite_eq_right a,m]

end NR15.Chamber
