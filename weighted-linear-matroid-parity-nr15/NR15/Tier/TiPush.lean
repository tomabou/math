import NR15.Tier.TiRun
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

theorem Run.push (v : Run sp u₀ count date t v₀)
    (a : Dates cards goal count date) (m : t < goal)
    (l : count (t+e) = count t+1) (p : Stamp cards t)
    (y : used (watch sp) (t+e) = used (watch sp) t + payment (watch sp) t)
    (v₁ : Data F) :
    Run sp u₀ count date (t+e)
      (v₀.add e (oldPin sp (count t)) (payment (watch sp) t) v₁ (me sp)) := by
  have z := v.lower a m.le
  refine ⟨v.before.trans (Nat.le_add_right ..),v.from_eq,?_,?_,?_,?_,?_⟩
  · rw [l,length_push a m p z]
    rfl
  · rw [l,Pile.add]
    dsimp only
    have := v.ht
    omega
  · rw [sum_push,l,total_push a m p z y,v.total,v.len]
  · intro i h
    rw [under_items _ _ _ _ _ (show i < v₀.2.1 by rw [v.ht];omega),v.past _ h]
  intro i h b
  rw [l] at b
  by_cases r : i = count t
  · subst i
    rw [← v.ht,top_items,row,(a.alive _ m p).2,v.len,v.total]
  have q : u₀.2.1 + (i - start sp) < v₀.2.1 := by rw [v.ht];omega
  rw [under_items _ _ _ _ _ q]
  exact v.new i h (by omega)

theorem Run.go (v : Run sp u₀ count date t v₀)
    (a : Dates cards goal count date) (m : t < goal)
    (l : count (t+e) = count (t+1))
    (p : ¬Stamp cards t → payment (watch sp) t = 0)
    (y : used (watch sp) (t+e) = used (watch sp) t + payment (watch sp) t)
    (v₁ : Data F) :
    Run sp u₀ count date (t+e)
      (if Stamp cards t then
        v₀.add e (oldPin sp (count t)) (payment (watch sp) t) v₁ (me sp)
      else v₀.resize (longer v₀.1 e)) := by
  split
  next h => exact v.push a m (l.trans (a.alive _ m h).1) h y _
  next h => exact v.grow a m.le (l.trans (a.quiet _ m h)) (p h) y

end Spine
end NR15.Chamber
