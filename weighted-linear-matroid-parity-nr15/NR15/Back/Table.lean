import NR15.Back.Measure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Back
open Front (Book Fit Chief Query Step Sync)
variable {g : Book R V A sens} {s₀ s₁ s₂ : Front.State F X}
  {r₂ : Reply F} {test₀ : Measure.Answer F} {z₀ z₁ z₂ : Z × Hub F}
  {m₀ m₁ : Msg F} {base₀ : ℕ}
variable {f₀ f₁ f₂ : Film F}

open WP.Union (Pin)
abbrev Settings (F X : Type) := ((ℕ × ℕ) × ℕ × ℕ) ×
  Front.Mode X × Mem (Front.Slot F) × Rows
abbrev Index (F : Type) := Heap × Mem (Bool × Film F)
abbrev Request (F : Type) := (Pin × ℕ) × Film F × Film F
abbrev Scan (F X : Type) := (Settings F X × Index F) × Request F

namespace Settings
def baseId (r : Settings F X) := r.1.1.1
def speed (r : Settings F X) := r.1.1.2
def period (r : Settings F X) := r.1.2.1
def allowance (r : Settings F X) := r.1.2.2
def tall (r : Settings F X) := r.2.1.1.1.1
def amt (r : Settings F X) := r.2.1.1.1.2
def low (r : Settings F X) := r.2.1.1.2.1
def high (r : Settings F X) := r.2.1.1.2.2
def tile (r : Settings F X) := r.2.1.2.1
def board (r : Settings F X) := r.2.1.2.2
def files (r : Settings F X) := r.2.2.1
def total (r : Settings F X) := r.2.2.2
def part (r : Settings F X) (f : Film F) := side (tile r) (ink f)
def width (r : Settings F X) (f : Film F) := (part r f).1
def old (r : Settings F X) (i : ℕ) := dormant (files r i).1
def initial (r : Settings F X) (i : ℕ) :=
  if (files r i).2 = 0 then 0 else width r (old r i)
def target (r : Settings F X) (x : Film F) := outgoing (baseId r) (low r) x
end Settings

def active (v : Index F) (i : ℕ) := (v.2 i).1
def anchor (v : Index F) (i : ℕ) := (v.2 i).2
def emptyIndex (F : Type) [Field F] : Index F :=
  (((fun _ => 0),Forest.zero),fun _ => (false,shell F))

def same (h : ℕ) (v : Index F) (y d : Film F) :=
  Heap.label h v.1 (idOf y) = Heap.label h v.1 (idOf d)

def publish (h : ℕ) (v : Index F) (y d : Film F) : Index F :=
  (Heap.join h v.1 (idOf y) (idOf d),v.2)

def record (v : Index F) (i : ℕ) (x : Film F) : Index F :=
  (v.1,store v.2 i (true,x))

def muted (h : ℕ) (v : Index F) (d : Film F) (i : ℕ) :=
  active v i && decide (Heap.label h v.1 (idOf (anchor v i)) = Heap.label h v.1 (idOf d))

theorem muted_iff {v : Index F} : muted h v f₀ i = true ↔ active v i = true ∧
    same h v (anchor v i) f₀ := by simp only [muted,same,Bool.and_eq_true,decide_eq_true_eq]

structure Matches (g : Book R V A sens) (r : Settings F X) : Prop where
  mode : r.2.1 = g.env
  equal : ∀ i ∈ V, i < g.hi → Settings.files r i = g.file i
  seen : Seen R g.hue (Settings.total r)

variable {cfg₀ : Settings F X}

theorem Matches.depth (e : Matches g cfg₀) (w : Fit g s₀) : Settings.tall cfg₀ = Front.depth s₀ :=
  congrArg (fun z : Front.Mode X => z.1.1.1) (e.mode.trans w.mode.symm)

theorem Matches.panel (e : Matches g cfg₀) (x : Carries g f₀ i a) :
    Settings.part cfg₀ f₀ = g.panel i := by
  rw [Settings.part,x.ink,Settings.tile,e.mode];rfl

theorem Matches.hi (e : Matches g cfg₀) : Settings.high cfg₀ = g.hi := by
  rw [Settings.high,e.mode];rfl

theorem Matches.lo (e : Matches g cfg₀) : Settings.low cfg₀ = g.lo := by
  rw [Settings.low,e.mode];rfl

theorem Matches.board (e : Matches g cfg₀) : Settings.board cfg₀ = g.env.2.2 := by
  rw [Settings.board,e.mode]

theorem Matches.rate (e : Matches g cfg₀) : Settings.amt cfg₀ = g.amt := by
  rw [Settings.amt,e.mode];rfl

theorem Matches.old (e : Matches g cfg₀) (w : i ∈ g.domain) (l : i < g.hi) :
    Carries g (Settings.old cfg₀ i) i (g.val i) := by
  rw [Settings.old,e.equal i (g.genuine _ w l).1 l]
  have t : idOf (dormant (g.file i).1) = i := g.code i w
  refine ⟨t,rfl,.inl ⟨?_,?_,?_,rfl⟩,fun _ => rfl,w⟩ <;> rw [t] <;> assumption

end Back
end NR15.WP
