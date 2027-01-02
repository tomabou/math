import NR15.Root.PhaseStable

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

def blank : Answer := (0,fun _ => 0,fun _ => true)
def opening (v : View F) : Pair F := ((blank,startGrid v),(blank,startGrid v))

theorem initial (R G : ℕ) (w : Setup M W o rank γ id v) :
    Sound M W ∅ ∅ o o o rank γ id v R G (opening v) := by
  have h : Seen M W ∅ o o rank γ id v (blank,startGrid v) := by
    refine ⟨⟨w,.start,rfl,?_,?_⟩,w.start_visible⟩
    · intro i
      simp [Port.chosen,blank]
    intro i m
    simp [blank,m]
  exact ⟨⟨h,h,rfl,Subset.refl _,.refl,le_rfl⟩,viable.zero _ _,fun _ => Nat.zero_le _,
    fun _ _ => rfl⟩

def beginJob (F : Type) [Field F] [DecidableEq F] :
    Job F (View F) (Pair F) :=
  (boot F).seq (Job.step (fun x => ((blank,x),(blank,x))) (by circuit))

theorem first_run : (beginJob F).Runs v (opening v) (bootFee v+1) :=
  ⟨_,boot_runs,⟨rfl,Nat.zero_lt_succ _⟩⟩

end NR15.Root.Board.Phase
