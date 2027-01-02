import NR15.Root.TendCollect

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tend
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Hall Cargo
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T X Q D U : Finset I}
    {h k d : I → I} {χ : I → Bool} {ρ : I → ℕ} {x y z : I} {i j n : ℕ}
    {R V H P J : Finset ℕ} {e e' : ℕ → Role I F} {t : Bool → I}


variable {f a : I → F}

open Display Carrier
variable {Z A A₁ W : Finset I} {Y : ℕ → Finset I} {v : ℕ → I → F}
    {D₀ : Port.Factors F} {r : ℕ → ℕ} {o : I → ℕ} {L : Mem Bool} {f₀ f₁ : Mem ℕ}
    {c₀ c₁ : Cargo.Canvas F} {s s₁ s₂ : Stack} {m l p q p₁ q₁ X₀ r₀ N : ℕ}
    {E : Gate.Board} {b b' : Cards F} {ε : ℝ} {δ : 0 < ε}
    {ℒ : Grid F} {z₀ : Carrier.Notes F} {desk : Cargo.Desk F}
    {permit : ℕ → Finset I → Prop} {J₁ : Job F (TF.Request F) (Loom.Package F)}

def output (x : Parcel) (i : ℕ) :=
  if take x i then ({x.1.2.2 i,i} : Finset ℕ) else ∅

theorem collected (x : Parcel) (n : ℕ) :
    Book.Good (collect x n) ((support (x.2.front n)).biUnion (output x)) := by
  induction n with
  | zero =>
    rw [show support (x.2.front 0) = ∅ by simp [support,Stack.front],biUnion_empty]
    exact Book.empty
  | succ n ih =>
    rw [collect,Stack.front_succ,biUnion_insert]
    unfold append
    by_cases m : take x (x.2.2 n) = true
    · simp only [m,ite_true,output,insert_union,singleton_union]
      exact push_spec (push_spec ih _) _
    simp [m,output]
    exact ih

theorem gathered (x : Parcel) :
    Stack.Lists (gather x) ((support x.2).biUnion (output x)) :=
  (collected x x.2.1).lists

end NR15.Root.Tend
