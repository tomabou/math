import NR15.Tier.TiDates
import NR53.RapidWalk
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

abbrev Tot (F : Type) := ℕ × ℕ × F
abbrev Cell (F : Type) := ℕ × ℕ × F × Tot F

def scalar (a : FrameAt F) : Cell F := (a.1,a.2.1,a.2.2.1,a.2.2.2.2)
def item (u : Pile F) (i : ℕ) := scalar (u.2.2 i)
def headSum (u : Pile F) := Pile.prefixAt u u.2.1

def combine (b : Tot F) (k pin len : ℕ) (c : F) : Tot F :=
  (b.1+len,b.2.1+(if k = pin then len else 0),b.2.2+c)

structure SameScalars (u v : Pile F) : Prop where
  len : u.1 = v.1
  ht : u.2.1 = v.2.1
  val : ∀ i < u.2.1, item u i = item v i

theorem SameScalars.refl (u : Pile F) : SameScalars u u := ⟨rfl,rfl,fun _ _ => rfl⟩

theorem SameScalars.symm (v : SameScalars u₀ v₀) : SameScalars v₀ u₀ :=
  ⟨v.len.symm,v.ht.symm,fun i h => (v.val i (h.trans_eq v.ht.symm)).symm⟩

theorem SameScalars.trans (v : SameScalars u₀ v₀) (w : SameScalars v₀ w₀) :
    SameScalars u₀ w₀ :=
  ⟨v.len.trans w.len,v.ht.trans w.ht,fun i h =>
    (v.val i h).trans (w.val i (h.trans_eq v.ht))⟩

theorem SameScalars.same (v : SameScalars u₀ v₀) (a : t ≤ u₀.2.1) :
    Pile.prefixAt u₀ t = Pile.prefixAt v₀ t := by
  cases t with
  | zero => rw [Pile.prefix_zero,Pile.prefix_zero]
  | succ t =>
    rw [Pile.prefix_succ,Pile.prefix_succ]
    exact congrArg (fun c : Cell F => c.2.2.2) (v.val t a)

theorem SameScalars.head (v : SameScalars u₀ v₀) : headSum u₀ = headSum v₀ := by
  rw [headSum,headSum,← v.ht,v.same le_rfl]

theorem top_items (z : Data F) (l pin k : ℕ) (c : F) :
    item (u₀.add l pin c z k) u₀.2.1 =
      (u₀.1,pin,c,combine (headSum u₀) k pin u₀.1 c) := by
  unfold item
  rw [Pile.add]
  dsimp only
  rw [store_same];rfl

theorem under_items (z : Data F) (l pin k : ℕ) (c : F) (q : t < u₀.2.1) :
    item (u₀.add l pin c z k) t = item u₀ t := by
  simp [item,Pile.add,store,q.ne]

theorem sum_push (z : Data F) (l pin k : ℕ) (c : F) :
    headSum (u₀.add l pin c z k) = combine (headSum u₀) k pin u₀.1 c := by
  change Pile.prefixAt _ (u₀.2.1+1) = _
  rw [Pile.prefix_succ]
  exact congrArg (fun x : Cell F => x.2.2.2) (top_items z l pin k c)

end NR15.Chamber
