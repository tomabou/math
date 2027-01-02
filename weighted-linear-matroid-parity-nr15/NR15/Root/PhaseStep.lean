import NR15.Root.PhaseRun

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

structure Limit (R G : ℕ) (v : View F) : Prop where
  cap : 0 < G
  ample : 4096 ≤ R
  rows : 2*black v+1 ≤ R

structure Seen (M : Matrix (Plain I Y) (Plain I Y) F) (W U : Finset I)
    (o a : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (P : Plate F) : Prop
    extends Record M W U o a rank γ id v P.1 where
  display : Display M W U o a rank id v P.2

structure Period (M : Matrix (Plain I Y) (Plain I Y) F) (W U U₀ : Finset I)
    (o a c : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (P : Pair F) : Prop where
  cur : Seen M W U o a rank γ id v P.1
  base : Seen M W U₀ o c rank γ id v P.2
  zero : Port.width P.2.2 = 0
  lower : U₀ ⊆ U
  weak : Slots.Weak rank c a
  cap : P.2.1.1 ≤ P.1.1.1

def plea (R G : ℕ) (v : View F) (P : Pair F) (y : Answer) : Input F :=
  ((R,G),(v,y),P)

structure Step (M : Matrix (Plain I Y) (Plain I Y) F) (W U U₀ : Finset I)
    (o a c : ∀ i,Y i) (rank : ∀ i,Y i → ℕ) (γ : Plain I Y → Bool)
    (id : Plain I Y → ℕ) (v : View F) (P : Pair F)
    (V : Finset I) (b : ∀ i,Y i) (y : Answer) : Prop
    extends Period M W U U₀ o a c rank γ id v P where
  post : Record M W V o b rank γ id v y
  sub : U ⊆ V
  rise : Slots.Weak rank a b
  one : y.1 = P.1.1.1+1

variable {V : Finset I}
variable (s₀ : Step M W U U₀ o a c rank γ id v P V b y₁)
include s₀

theorem Step.prevs : U₀ ⊆ V := s₀.lower.trans s₀.sub
theorem Step.rising : Slots.Weak rank c b := s₀.weak.trans s₀.rise
theorem Step.more : P.2.1.1 < y₁.1 := s₀.cap.trans_lt (by rw [s₀.one]; exact Nat.lt_succ_self _)
theorem Step.after : P.1.1.1 < y₁.1 := by rw [s₀.one]; exact Nat.lt_succ_self _

theorem Step.hasActual : Fit ((v,y₁),P.1) :=
  ⟨gap_positive s₀.cur.toRecord s₀.post s₀.sub s₀.rise s₀.after,
    gap_fits s₀.cur.toRecord s₀.post s₀.sub s₀.rise⟩

theorem Step.hasSince : Fit ((v,y₁),P.2) :=
  ⟨gap_positive s₀.base.toRecord s₀.post s₀.prevs s₀.rising s₀.more,
    gap_fits s₀.base.toRecord s₀.post s₀.prevs s₀.rising⟩

end NR15.Root.Board.Phase
