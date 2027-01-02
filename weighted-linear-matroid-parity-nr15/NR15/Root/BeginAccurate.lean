import NR15.Root.BeginSource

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

include w settings basis

theorem black_le : black v ≤ R := by have := settings.lim.rows;omega
theorem covers : Gallery.Prepared M W ∅ o o rank γ id v start own₀ act N R ε
    (Tax.wage Q₀ R g G H₁ ε 1) := by
  have fit : Tax.rate Q₀ R g 1 (startGrid v) :=
    basis.fits basis.origin (Tax.origin (v:=v) (o:=o) basis).inside
  exact Gallery.prepared (Phase.initial g R w).cur (all_stars ..) w.new
    settings.room (black_le w basis settings)
    (Fare.covers (basis.setup basis.origin) basis.extra fit (basis.cover basis.origin))
include named
theorem accurate :
    Gate.New.Accurate (plan jKit) (table v (2*N+1))
      (consume v start (startPlace v (2*N+1) φ).c) := by
  obtain ⟨x,_⟩ := first w named N
  have f := Haul.print x (covers w basis settings).office
    (fun _ u _ a => current_permit u a _)
  have t : Haul.Size (plan jKit) (startPlace v (2*N+1) φ).c
      (startPlace v (2*N+1) φ).d :=
    ⟨basis.fit,show total v + 0 ≤ N by have := settings.room;omega,Nat.zero_le _,
      charge.trans ((black_le w basis settings).trans ((Nat.le_succ _).trans basis.extra)),
      (Fare.context (basis.setup basis.origin)).large⟩
  obtain ⟨a,b⟩ := t.board x.rack.packed.layout.short
  exact ⟨x.rack.packed.table Display.Credit.refl f,a,b,t.height⟩

end NR15.Root.Board.Begin
