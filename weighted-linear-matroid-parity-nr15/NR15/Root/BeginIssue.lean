import NR15.Root.BeginSpare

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

open Cargo
include w basis settings space named nc size sound

theorem issue_first (δ : 0 < ε) :
    let z := startPlace v (2*N+1) φ
    let p := (act).card
    let q := (rich own₀ (color γ) act).card
    let charge := bid (capacity v) (Tax.wage Q₀ R g G H₁ ε 1) (color γ) act + 1
    ∃ u₁ : Place (Axis I Y) F,
      (distribute δ J₁).Runs ((chamber v start,Begin.list v),z.c) u₁.c charge ∧
      Gallery.Current M W ∅ o o rank γ id v start own₀ N u₁ ∧
      Tax.Room N Q₀ R L₀ own₀ (color γ) u₁ ∧
      Tax.deposit jKit own₀ (color γ) u₁ p q ≤ 15*(N*Q₀) ∧
      Cargo.Flow (capacity v) z.c u₁.c p q ∧
      Scope (remaining M o o ∅) rank o o own₀ (W \ ∅) u₁.S ∧ u₁.d = Marks.blank u₁.c := by
  intro z p q charge
  have a := all_stars I rank o
  have b := (Phase.initial R g w).cur
  have ax := first w named N
  have f : Display.Fits (remaining M o o ∅) own₀ ∅ (namesOf Y (W \ ∅))
      (world rank o o (W \ ∅)) z.V z.e act :=
    ⟨by rw [empty_union];exact a.yard b.form nc,by rw [empty_union];exact a.disjoint,
      disjoint_empty_left _,realm_world a,fun _ t => (notMem_empty _ t).elim⟩
  have r := covers w basis settings
  have l : Cargo.tick z.c + (act).card < Cargo.cap z.c := by
    have e := (bounded w size (black_le w basis settings)).1
    have y := settings.room
    change 0+(act).card < 2*N+1
    omega
  obtain ⟨c,R',V',H',e,g',time,rack,flow⟩ :=
    issue (A₀:=z) r ax.1.rack f (listed w) l a.all sound δ
  let u₁ : Place (Axis I Y) F :=
    ⟨act,R',V',H',e,g',c,Marks.blank c,p,(Spine.dark (color γ) act).card⟩
  obtain ⟨t,a,b⟩ := spare w settings space size u₁ rfl rfl rack flow rfl rfl G H₁
  exact ⟨u₁,time,t,a,b,flow,scope w nc,rfl⟩

end NR15.Root.Board.Begin
