import NR15.Root.BeginJob
import NR15.Root.FareBoot
import NR15.Root.TaxLoop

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

variable {T : ℝ} {ans : Gate.Track.Answer F} {c₀ : Cargo.Canvas F}
include basis settings
theorem base_time : bootFee v + 1 ≤ 16*N*Q₀ + 8 := by
  have p : total v + 1 ≤ N := by have := settings.room; omega
  have q : black v + 1 ≤ Q₀ := by have := settings.lim.rows;have := basis.extra;omega
  have z := Nat.mul_le_mul p q
  unfold bootFee
  rw [mul_assoc,mul_assoc 16]
  omega

theorem run (φ : ℕ → Axis I Y)
    (a : Gate.Track.init 5 ε (Gate.Track.seed jKit (table v (2*N+1))
      (consume v start (startPlace v (2*N+1) φ).c)) ans T)
    (t : (distribute δ J₁).Runs ((chamber v start,Begin.list v),(startPlace v (2*N+1) φ).c)
      c₀ (l+1)) :
    (Begin.job δ J₁).Runs (Tax.pack v jKit R g)
      (Tax.pack v jKit R g,(start,((startPlace v (2*N+1) φ).c,ans.2),c₀,N,Q₀),true)
      (⌈T⌉₊+l+(16*N*Q₀+8)) := by
  let x := Tax.pack v jKit R g
  let y := (x,start)
  let z := (startPlace v (2*N+1) φ).c
  let r := (y,z)
  let desk := chamber v start
  let data : ListOf F := (((r,ans.2),desk),Begin.list v)
  let u := ⌈T⌉₊+l+(16*N*Q₀+8)
  have cp : 2*total v+1 ≤ N := settings.room
  have w : N ≤ N*Q₀ := Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt basis.posQ)
  have b : 2*N+1 ≤ u := by unfold u;rw [mul_assoc 16];omega
  have n : total v + 1 ≤ u := by omega
  have e : 2*total v + 1 ≤ u := by omega
  have p : 0 < u := by omega
  have q : T ≤ (u:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by unfold u;omega))
  let entry := Gate.Track.seed jKit (table v (2*N+1)) (consume v start z)
  have launch₀ : (launch F δ).Runs r ans.2 u := by
    refine ⟨(r,consume v start z),⟨rfl,rfl,?_⟩,entry,⟨rfl,p⟩,ans,⟨T,a,q,p⟩,rfl,p⟩
    change 2*total v + 1 + total v + 1 ≤ u
    omega
  exact ⟨y,⟨rfl,(Phase.beginJob F).mono Phase.first_run
      ((base_time basis settings).trans (Nat.le_add_left ..))⟩,r,⟨rfl,rfl,n⟩,
    (r,ans.2),⟨rfl,launch₀⟩,((r,ans.2),desk),⟨rfl,rfl,e⟩,data,⟨rfl,rfl,e⟩,
    (data,c₀),⟨rfl,(distribute δ J₁).mono t (by omega)⟩,rfl,p⟩

end NR15.Root.Board.Begin
