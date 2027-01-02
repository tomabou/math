import NR15.Root.BeginAccurate

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I J : Type} [Field F] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ} {i j : J} {k : I} {X : Finset J} {Z U W : Finset I}
  {M : Matrix (Plain I Y) (Plain I Y) F}
  {K B : Matrix (Axis I Y) (Axis I Y) F} {χ : Axis I Y → Bool}
  {S T Q D E G : Finset (Axis I Y)} {x y z : Axis I Y} {h p : Axis I Y → Axis I Y}
open Stroll Marks Port Gate.Track
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ y₁ : Port.Answer} {s t : Stack}
    {l n m : ℕ} {D₀ D₁ : Port.Factors F} {A L : Grid F} {ε : ℝ}
    {N R G X₀ k₀ k₁ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ}
    {kit : Kit} {level : Level} {cache cache' : Cache F} {rep : Gate.Horizon.Report F}
    {P H : Finset ℕ} {H₀ : Finset J} {V₀ : Finset I}
    {u u₁ u₂ u₃ : Place (Axis I Y) F} {j₀ : ℕ}
    {δ : 0 < ε} {s₀ : Phase.Pair F} {bench : Cargo.Desk F}

variable {thin sum bill : ℕ}


open Fare
variable {g Q₀ Y₀ H₁ W₀ W₁ : ℕ} {U₁ : Finset I} {c₁ : ∀ i, Y i}

variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    {p₃ q₃ p₄ q₄ L₀ : ℕ} {u₄ u₅ u₆ : Place (Axis I Y) F}
    {J₁ : Job F (TF.Request F) (Loom.Package F)}
open Gallery

variable {φ : ℕ → Axis I Y} {d : ℕ}
    (w : Board.Setup M W o rank γ id v)
    (basis : Fare.Basis N Q₀ R g G H₁ ε)
    (settings : Phase.Settings N R g ε v H₀)
    (space : Space (total v) N Q₀ R L₀)
    (nc : NoCycle (remaining M o o ∅) rank o o)
    (size : (complex Y).card ≤ R)
    (named : Named (slot v id) (color γ) (namesOf Y (W \ ∅)) v (2*N+1) φ)
    (sound : TF.Sound F J₁)
local notation "jKit" => Band.kit N Q₀ G H₁
local notation "act" => stars I rank o
local notation "own₀" => Begin.owner I rank o
local notation "start" => Phase.opening v

variable (unit₀ : Place (Axis I Y) F)
    (src : unit₀.S = stars I rank o)
    (sheet : unit₀.d = Marks.blank unit₀.c)
    (rack : Cargo.Rack (remaining M o o ∅) (Begin.owner I rank o) (priority I rank) (slot v id)
      (color γ) unit₀.S (namesOf Y (W \ ∅)) (world rank o o (W \ ∅)) N
      (valid rank o o (W \ ∅) id v) (chamber v (Phase.opening v))
      unit₀.R unit₀.V unit₀.H unit₀.e unit₀.g unit₀.c unit₀.S.card (Spine.dark (color γ) unit₀.S).card)
    (fl : Cargo.Flow (capacity v) (canvas v (2*N+1) (startGrid v)) unit₀.c unit₀.S.card
      (Cargo.rich (Begin.owner I rank o) (color γ) unit₀.S).card)
    (pe : unit₀.p = unit₀.S.card)
    (q : unit₀.q = (Spine.dark (color γ) unit₀.S).card)
include w settings space size src sheet rack fl pe q
set_option maxHeartbeats 700000 in
theorem spare (G H₁ : ℕ) :
    Gallery.Current M W ∅ o o rank γ id v start own₀ N unit₀ ∧
    Tax.Room N Q₀ R L₀ own₀ (color γ) unit₀ ∧
    Tax.deposit (Band.kit N Q₀ G H₁) own₀ (color γ) unit₀ unit₀.S.card
      (Cargo.rich own₀ (color γ) unit₀.S).card ≤ 15*(N*Q₀) := by
  have black : black v ≤ R := by have := settings.lim.rows;omega
  obtain ⟨small,rich⟩ := bounded w size black
  rw [←src] at small rich
  have mass : Cargo.mass unit₀.c ≤ total v + unit₀.S.card := fl.size
  have ink : Cargo.load unit₀.c ≤ R + 3*(Cargo.rich own₀ (color γ) unit₀.S).card :=
    fl.black.trans (Nat.add_le_add (charge.trans black) le_rfl)
  have z := space.dark
  have y := space.room
  have t := space.limit
  have t' := space.simple
  have a : Decay.left own₀ unit₀.S unit₀.V unit₀.e ≤ total v * (logFactor (total v)+2) :=
    (Decay.upper rack.packed.surface.toFile (Subset.refl _) small).trans (Nat.mul_le_mul_right _ small)
  have b : Decay.right own₀ (color γ) unit₀.S unit₀.V unit₀.e ≤ 2*R * (logFactor (total v)+2) :=
    (Decay.upper rack.packed.surface.toFile (Cargo.rich_sub ..) small).trans (Nat.mul_le_mul_right _ rich)
  have c₀ : Cargo.tick unit₀.c ≤ 0 + unit₀.S.card := fl.steps
  have c₁ : Cargo.cap unit₀.c = 2*N+1 := fl.cap
  have d₀ := Cargo.dark_le (χ:=color γ) (S:=unit₀.S) (h:=own₀)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [pe,q];exact rack
  · rw [sheet];exact Marks.Clear.blank _
  · omega
  · constructor <;> omega
  exact deposit (h:=own₀) (χ:=color γ) G H₁ unit₀ (by omega) (by omega) (by omega) (by omega)

end NR15.Root.Board.Begin
