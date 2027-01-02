import NR15.Tier.TiTotals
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
namespace Spine
variable {sp : Spine F}

def init (i k h : ℕ) (u : Moment F) (count : ℕ → ℕ) (v : Pile F) : Spine F :=
  ((k,h,i),(count u.1,v.1,headSum v),u)

structure Run (sp : Spine F) (v : Pile F) (count date : ℕ → ℕ) (t : ℕ)
    (w : Pile F) : Prop where
  before : (watch sp).1 ≤ t
  from_eq : start sp = count (watch sp).1
  len : w.1 = length sp date (count t) t
  ht : w.2.1 = v.2.1 + (count t - start sp)
  total : headSum w = totals sp date (count t) t
  past : ∀ i < v.2.1, item w i = item v i
  new : ∀ i, start sp ≤ i → i < count t →
    item w (v.2.1 + (i - start sp)) = row sp date i

theorem initial_run (v : SameScalars u₀ v₀) (u : Moment F) :
    Run (init i₀ k₀ r₀ u count u₀) u₀ count date u.1 v₀ := by
  refine ⟨le_rfl,rfl,?_,?_,?_,?_,?_⟩
  · simp [length,init,start,initial,watch,longer,v.len]
  · simp [init,start,v.ht]
  · simp only [totals,init,start,base,watch,used_initial,ite_true,add_zero]
    split_ifs <;> simp [v.head]
  · exact fun i h => (v.val i h).symm
  intro i l e
  exact (e.not_ge l).elim

theorem Run.lower (v : Run sp u₀ count date t v₀)
    (a : Dates cards goal count date) (m : t ≤ goal) :
    start sp ≤ count t := v.from_eq.trans_le (a.mono v.before m)

theorem Run.grow (v : Run sp u₀ count date t v₀)
    (a : Dates cards goal count date) (m : t ≤ goal)
    (l : count (t+e) = count t)
    (p : payment (watch sp) t = 0)
    (y : used (watch sp) (t+e) = used (watch sp) t + payment (watch sp) t) :
    Run sp u₀ count date (t+e) (v₀.resize (longer v₀.1 e)) := by
  refine ⟨v.before.trans (Nat.le_add_right ..),v.from_eq,?_,?_,?_,v.past,?_⟩
  · rw [Pile.resize,l,length_grow a m (v.lower a m) v.before]
    dsimp only
    rw [v.len]
  · rw [l];exact v.ht
  · rw [l,total_grow p y];exact v.total
  intro i p q
  rw [l] at q
  exact v.new i p q

end Spine
end NR15.Chamber
