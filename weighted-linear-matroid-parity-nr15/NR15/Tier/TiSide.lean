import NR15.Tier.TiSeed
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

theorem Pairing.shelf (v : Pairing R x color h K σ k b t z i j A s)
    (u : Stacked R x P) (d₀ : Pile.Sums k.val (piles n x k)) :
    SameScalars (unitShelf i.val k.val (coil s)) (piles n x k) := by
  have y := v.data
  have r : Twin R i j := ⟨y.part.left,y.part.right,y.part.diff,y.part.only⟩
  have f := (lengths r u).symm.trans y.coil.len.symm
  have a := y.ready.depths
  have l := v.either
  apply SameScalars.symm
  refine seed_eq (a _) d₀ ?_ ?_
  · rcases l with rfl|rfl
    · exact f
    exact y.coil.len.symm
  intro e
  have g := (small r u y.ready.tight).unit (chain r)
    (Nat.pos_of_ne_zero (mt (a i).head.mpr (f.trans_gt e).ne'))
  have m : R.ofAxis k = R.ofAxis i := (of_part y.part l).1
  refine ⟨g.one k m,g.lens k m,g.pins k m,?_⟩
  rcases l with rfl|rfl
  · rw [ite_eq_left rfl,g.zero]
  rw [ite_eq_right (mt Fin.ext r.diff.symm),y.coil.top e]

def entryPile (z : Agenda F) (i k : ℕ) (old : Pile F) : Pile F :=
  if localPair z then unitShelf i k (coil (peak z)) else old

def entryPin (z : Agenda F) (i old : ℕ) : ℕ := if localPair z then i else old

def source (origin : Cabinet F) (i k : Fin n) (z : Agenda F) :=
  entryPile z i.val k.val (piles n origin k)

def bookSpine (origin : Cabinet F) (i k h : Fin n) (z : Agenda F)
    (count : ℕ → ℕ) : Spine F :=
  Spine.init (entryPin z i.val (currentPin n origin k).val) k.val h.val
    (tag z) count (source origin i k z)

def Recorded (origin x : Cabinet F) (i k h : Fin n) (z : Agenda F)
    (count date : ℕ → ℕ) (t : ℕ) :=
  Spine.Run (bookSpine origin i k h z count) (source origin i k z) count date t
    (piles n x k)

theorem Pairing.recorded (v : Pairing R x color h K σ k b t z i j A s)
    (u : Stacked R x P) (d₀ : Pile.Sums k.val (piles n x k))
    (e : enters z t) : Recorded origin x i k h z count date t := by
  have y : SameScalars (source origin i k z) (piles n x k) := by
    rw [source,entryPile,ite_eq_left v.history.1,v.peak e]
    exact v.shelf u d₀
  unfold Recorded bookSpine
  exact (v.entry e) ▸ Spine.initial_run y (tag z)

end NR15.Chamber
