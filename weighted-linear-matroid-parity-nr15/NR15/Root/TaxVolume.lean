import NR15.Root.GalleryLink
import NR15.Root.FarePeak

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Tax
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

structure Volume (R g : ℕ) (o a : ∀ i,Y i) (t : Phase.Pair F) (W : ℕ) : Prop where
  peak : Fare.Peak R g W
  inside : Fare.Within R g W (Port.width t.1.2)
  bound : W ≤ (changes o a).card*2 + 2*g + 1

variable (pr : Phase.Progress M W U V₀ o a c rank γ id v N R g ε H₀ s₀ thin sum bill)
include pr
theorem thin_width (pos : 0 < g) (f : g^8 < R) :
    Port.width s₀.1.2 ≤ (changes o a).card*2 + 2*g := by
  have p := pr.capBase ((Nat.pow_le_pow_right
    pos
      (by decide : 5 ≤ 8)).trans_lt f)
  rw [gap_count pr.base.toRecord pr.cur.toRecord pr.lower pr.weak] at p
  have u : changes c a ⊆ changes o a := by
    intro i p
    have h := (pr.weak i).resolve_left (Ne.symm (mem_changes.mp p))
    exact mem_changes.mpr fun e => ((rank_le pr.base.trace.rise i).trans_lt h).ne (congrArg _ e)
  have y := card_le_card u
  have z := pr.capNow
  omega
variable (basis : Fare.Basis N Q₀ R g G H₁ ε)
include basis
omit pr in
theorem origin : Volume R g o o (Phase.opening v) 1 :=
  ⟨basis.origin,⟨Phase.viable.zero ..,fun _ => Nat.zero_le _⟩,by omega⟩
variable {s₁ : Phase.Pair F} {thin₁ sum₁ bill₁ : ℕ}
    (vol : Volume R g o a s₀ W₀)
include vol
theorem Volume.grow
    (pr₁ : Phase.Progress M W (U ∪ Z) U₁ o b c₁ rank γ id v N R g ε H₀ s₁ thin₁ sum₁ bill₁)
    (step : Slots.Weak rank a b) :
    Volume R g o b s₁ (Fare.grow R g W₀ (Port.width s₁.1.2)) := by
  refine ⟨vol.peak.next pr₁.bound,Fare.current pr₁.bound,?_⟩
  have y := card_le_card (Phase.changes_mono pr.cur.trace.rise step)
  have u := vol.bound
  unfold Fare.grow
  split
  next f => have := thin_width pr₁ basis.positive f;omega
  omega

end NR15.Root.Board.Tax
