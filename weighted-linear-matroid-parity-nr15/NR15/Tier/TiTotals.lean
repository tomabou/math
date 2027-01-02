import NR15.Tier.TiSpine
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

theorem total_push (v : Dates cards goal count date) (g : t < goal)
    (p : Stamp cards t) (l : start sp ≤ count t)
    (y : used (watch sp) (t+e) = used (watch sp) t + payment (watch sp) t) :
    totals sp date (count t + 1) (t+e) =
      combine (totals sp date (count t) t) (me sp)
        (oldPin sp (count t)) (length sp date (count t) t) (payment (watch sp) t) := by
  have w := (v.alive _ g p).2
  have r : count t + 1 ≠ start sp := by omega
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [totals,combine,length,ite_eq_right r,Nat.add_sub_cancel,w]
    by_cases h : count t = start sp
    · rw [← h,w];simp
    have b : date (start sp) ≤ date (count t-1) := by
      rcases lt_or_eq_of_le (show start sp ≤ count t-1 by omega) with m|m
      · exact (earlier v g.le m (by omega)).le
      rw [m]
    have a := v.past g.le (show count t-1 < count t by omega)
    rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
    omega
  · simp only [totals,combine,length,oldPin,ite_eq_right r,Nat.add_sub_cancel,w]
    by_cases h : count t = start sp
    · simp [← h,w]
    have b : date (start sp) ≤ date (count t-1) := by
      rcases lt_or_eq_of_le (show start sp ≤ count t-1 by omega) with m|m
      · exact (earlier v g.le m (by omega)).le
      rw [m]
    have a := v.past g.le (show count t-1 < count t by omega)
    simp only [ite_eq_right h]
    split_ifs <;> omega
  simp only [totals,combine,y,add_assoc]

theorem total_grow (p : payment (watch sp) t = 0)
    (y : used (watch sp) (t+e) = used (watch sp) t + payment (watch sp) t) :
    totals sp date i₀ (t+e) = totals sp date i₀ t := by
  simp only [totals,y,p,add_zero]

theorem length_push (v : Dates cards goal count date) (g : t < goal)
    (p : Stamp cards t) (l : start sp ≤ count t) :
    length sp date (count t+1) (t+e) = e := by
  rw [length,ite_eq_right (by omega),Nat.add_sub_cancel,(v.alive _ g p).2,Nat.add_sub_cancel_left]

end Spine
end NR15.Chamber
