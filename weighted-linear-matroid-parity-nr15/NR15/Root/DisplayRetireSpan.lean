import NR15.Root.DisplayRetire

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {s : Stack}

local notation "past" => retire B s t

variable (v : Layout B Y t b)
  (c : ∀ i ∈ support s, t < Gate.expiry B i)

include c

theorem retire_past (p : a ≤ t) :
    Gate.existsAt past i a = Gate.existsAt B i a := by
  rw [Bool.eq_iff_iff,Gate.existsAt_iff,Gate.existsAt_iff,retire_rows,
    retire_names.2.2.1,retire_names.2.2.2]
  by_cases h : i ∈ support s
  · simp only [ite_eq_left h,p.trans_lt (c _ h),Nat.lt_succ_of_le p]
  rw [ite_eq_right h]

include v

theorem Layout.span : Span B Y z past Y z t m := by
  refine ⟨⟨⟨Subset.refl _,rfl,fun _ _ => retire_names.1,fun _ _ => retire_names.2.1,
    ?_⟩,le_rfl,fun _ d _ => d,fun _ h _ => retire_past c h,fun _ _ => rfl⟩,
    .refl,v.short,fun _ _ _ d h => (h d).elim⟩
  intro i d j f
  rw [Bool.eq_iff_iff,Gate.gate_iff,Gate.gate_iff,retire_cols,
    retire_names.2.2.1,retire_past c (v.born _ d)]

omit c in
theorem Layout.retired (p : t+1 < b) : Layout past Y (t+1) b := by
  refine ⟨⟨v.short,p,?_,?_,?_⟩,v.small,v.mono⟩
  · intro i d
    rw [retire_names.2.2.1]
    exact Nat.le_succ_of_le (v.born _ d)
  · intro i d
    rw [retire_names.2.2.2]
    by_cases g : i ∈ support s
    · rw [ite_eq_left g]; exact fun c => c.false.elim
    rw [ite_eq_right g]; exact fun c => v.stop i d (by omega)
  intro i d
  rw [retire_names.2.1]; exact v.family _ d

omit c in
theorem Layout.retire_focus (p : t+1 < b) (g : Focus B H t) :
    Focus past (H \ support s) (t+1) := by
  intro i
  rw [mem_sdiff,← g i,← v.delay (Nat.le_succ _) p,Gate.existsAt_iff,Gate.existsAt_iff,
    retire_rows,retire_names.2.2.1,retire_names.2.2.2]
  by_cases f : i ∈ support s <;> simp [f]

end NR15.Root.Display
