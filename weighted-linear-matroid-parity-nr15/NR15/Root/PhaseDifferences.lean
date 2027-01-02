import NR15.Root.PhaseMeter

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Phase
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
open Vault
variable [DecidableEq F] {γ : Plain I Y → Bool} {id : Plain I Y → ℕ}
    {v : Port.View F} {y₀ : Port.Answer} {s t : Stack} {l n m : ℕ}
    {D₀ : Port.Factors F} {A L : Grid F} {ε : ℝ}

open Port
variable {y₁ : Answer} {l₁ : ℕ}

variable {R₀ G₀ G₁ k₀ k₁ : ℕ} {U₀ U₁ : Finset I}
    {D₁ D₂ : Factors F} {flag : Bool}

variable {W₀ : Finset I} {P : Pair F} {y₂ : Answer} {G R k l' : ℕ}

open NR15.Root.Mileage (Scale)
variable {V : Finset I} {N K₀ : ℕ} {H : Finset J}

open Real
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.size_now :
    (via v P.1.1 y₁).1 = (changes a b).card*2 + 2 := by
  rw [gap_count s₀.cur.toRecord s₀.post s₀.sub s₀.rise,s₀.one]
  omega

theorem Step.size_all :
    (via v P.2.1 y₁).1 = (changes c b).card*2 + (y₁.1-P.2.1.1)*2 :=
  gap_count s₀.base.toRecord s₀.post s₀.prevs s₀.rising

theorem Step.triangle :
    (via v P.2.1 y₁).1 ≤ (via v P.2.1 P.1.1).1 + (via v P.1.1 y₁).1 := by
  rw [s₀.size_all,s₀.size_now,
    gap_count s₀.base.toRecord s₀.cur.toRecord s₀.lower s₀.weak]
  have x := s₀.one
  have z := change_triangle c a b
  omega

theorem Step.final_size : (via v P.2.1 y₁).1 ≤ (changes o b).card*2 + y₁.1*2 := by
  have u : changes c b ⊆ changes o b := by
    intro i p
    have h := (s₀.rising i).resolve_left (Ne.symm (mem_changes.mp p))
    exact mem_changes.mpr fun e => ((rank_le s₀.base.trace.rise i).trans_lt h).ne (congrArg _ e)
  rw [s₀.size_all]
  have t := card_le_card u
  omega

theorem Step.widen : (via v P.1.1 y₁).1 ≤ (via v P.2.1 y₁).1 := by
  have u : changes a b ⊆ changes c b := by
    intro i p
    have h := (s₀.rise i).resolve_left (Ne.symm (mem_changes.mp p))
    exact mem_changes.mpr fun e => ((rank_le s₀.weak i).trans_lt h).ne (congrArg _ e)
  rw [s₀.size_all,s₀.size_now]
  have t := card_le_card u
  have v := s₀.more
  omega

theorem Step.dimension (w : Limit R G v) (cap : y₁.1 ≤ G)
    (r : rankBase R H) (x : tight R G v P) (u : R ≤ G^8) (d : G^5 < R) :
    ((via v P.1.1 y₁).1:ℝ) ≤ 2*√(R:ℝ)+2*thin H a b ∧
    ((via v P.2.1 y₁).1:ℝ) ≤ 2*√(R:ℝ)+2*thin H a b ∧
    ((via v P.2.1 y₁).1:ℝ) ≤ √(R:ℝ)/2+2*(thin H c a + (thin H a b:ℝ)) := by
  have t := Slots.limit_mid w.ample d.le
  have k : (1:ℝ) ≤ G := by exact_mod_cast w.cap
  have f := Mileage.square_root (x u d)
  have l : ((via v P.2.1 y₁).1:ℝ) ≤ (via v P.2.1 P.1.1).1 + ((via v P.1.1 y₁).1:ℝ) :=
    by exact_mod_cast s₀.triangle
  have p : (thin H c b:ℝ) ≤ thin H c a + (thin H a b:ℝ) :=
    by exact_mod_cast thin_triangle H c a b
  have y : (changes c b).card*2 + (y₁.1-P.2.1.1)*2 ≤
      (thin H c b + (univ \ H).card)*2 + G*2 :=
    Nat.add_le_add (Nat.mul_le_mul_right _ (head_count H c b))
      (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans cap))
  have z : ((via v P.2.1 y₁).1:ℝ) ≤ ((thin H c b:ℝ) + (univ \ H).card)*2 + G*2 := by
    rw [s₀.size_all]
    exact_mod_cast y
  have i : ((via v P.1.1 y₁).1:ℝ) ≤ ((thin H a b:ℝ) + (univ \ H).card)*2 + 2 := by
    rw [s₀.size_now]
    exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right 2 (head_count H a b)) 2
  unfold rankBase at r
  constructor
  · linarith
  constructor <;> linarith

end NR15.Root.Board.Phase
