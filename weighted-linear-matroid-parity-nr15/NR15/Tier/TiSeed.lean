import NR15.Tier.TiPush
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

def seed (i k : ℕ) (c : Coil F) : Pile F :=
  if c.1 = 0 then blankPile F
  else (blankPile F).add c.1 i c.2 ((0,0),fun _ => 0,fun _ _ => 0,fun _ => 0) k

def unitShelf (i k : ℕ) (c : Coil F) : Pile F :=
  seed i k (c.1,if k = i then 0 else c.2)

theorem seed_zero (b : TrueDepth u₀) (h : u₀.1 = 0) (a : (0:ℕ) = v₀.1)
    (r : v₀.2.1 = 0) : SameScalars u₀ v₀ :=
  ⟨h.trans a,((b.head.mp h).trans r.symm),fun _ q => by rw [b.head.mp h] at q;omega⟩

theorem seed_eq (a : TrueDepth u₀) (b : Pile.Sums k₀ u₀)
    (q : u₀.1 = (coil s).1)
    (y : 0 < (coil s).1 →
      u₀.2.1 = 1 ∧ u₀.top.1 = 0 ∧ u₀.top.2.1 = i₀ ∧
      u₀.top.2.2.1 = if k₀ = i₀ then 0 else (coil s).2) :
    SameScalars u₀ (unitShelf i₀ k₀ (coil s)) := by
  unfold unitShelf seed
  by_cases m : (coil s).1 = 0
  · rw [ite_eq_left m]
    exact seed_zero a (q.trans m) rfl rfl
  rw [ite_eq_right m]
  obtain ⟨v,r,f,g⟩ := y (Nat.pos_of_ne_zero m)
  refine ⟨q,v,fun i e => ?_⟩
  have z : i = 0 := by omega
  subst i
  have l := b 0 e
  simp only [Pile.prefix_succ,Pile.prefix_zero] at l
  simp only [Pile.top,Pile.datum,v,Nat.sub_self] at r f g
  erw [top_items]
  apply Prod.ext r
  apply Prod.ext f
  apply Prod.ext g
  change (u₀.2.2 0).2.2.2.2 = _
  simp only [l,r,f,g,ite_self]
  simp [headSum,combine,blankPile,Pile.prefix_zero]

end NR15.Chamber
