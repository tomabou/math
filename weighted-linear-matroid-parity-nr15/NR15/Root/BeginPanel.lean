import NR15.Root.BeginTable

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur


variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {h : I → I} {ρ : I → ℕ} {φ : ℕ → I}
  {v : Port.View F} {B : Gate.Board} {D : Port.Factors F} {z : Carrier.Notes F}
  {R : Finset ℕ} {i j k l m n t b : ℕ} {mask : Mem Bool}
open Hall Pipe Display

variable (a : Named ι χ U v b φ)
include a
local notation "R₀" => Gate.rows (table v b)

omit a in
theorem plus_self (R : Finset ℕ) : Pipe.plus _root_.id R = R := by simp [Pipe.plus]
theorem Named.panel (m : ℕ) (z : Carrier.Notes F) :
    Panel ι χ m z (role F φ) R₀ ∅ _root_.id (table v b) := by
  refine ⟨?_,by rw [plus_self],?_,?_,a.paint,by simp,by simp,by simp,?_,
    by simp [Pipe.plus],by simp,by simp,by simp,by simp⟩
  · exact ⟨empty_subset _,fun _ _ => le_rfl,by simp,by simp,
      fun _ _ _ _ t h => (t.not_ge h).elim⟩
  · intro i w
    exact iff_of_false (row.mp w).1.not_ge (notMem_empty _)
  · intro i w
    change Gate.outgoing (table v b) i = ι (φ i)
    rw [a.inverse _ w,Gate.outgoing,right w]
    rfl
  exact ⟨by simp,fun _ _ _ _ t h => (t h).elim,by simp⟩

omit a in
def card (F : Type) [Field F] (i : ℕ) := Display.card 0 i i Stack.zero (Display.leafStore F i i)
omit a in
def cards (v : Port.View F) := tab (Display.vacant F) (Port.total v) (card F)
omit a in
theorem card_at (p : i ∈ R₀) : cards v i = card F i := tab_in _ _ (row.mp p).1
omit a in
theorem key_at (p : i ∈ R₀) : Display.key (cards v) i = i := by
  rw [Display.key,card_at p];rfl

theorem Named.layout : Layout (table v b) (cards v) 0 b := by
  refine ⟨⟨le_rfl,a.extent,?_,?_,by rw [cols];simp⟩,
    fun _ w => (key_at w).le,fun i w j t u => by rwa [key_at w,key_at t]⟩
  · intro i w;rw [Gate.born,right w];exact le_rfl
  intro i w _;rw [Gate.expiry,right w];rfl

theorem Named.labels :
    Labels ι χ (capacity v) (role F φ) R₀ _root_.id (table v b) (cards v) := by
  refine ⟨?_,?_,by simp,?_,?_,?_,?_,?_⟩
  · intro i p;rw [Display.kind,card_at p];rfl
  · intro i p;rw [reprAt,card_at p];rfl
  · intro i p j q
    rw [key_at p,key_at q]
    change i = j ↔ ({φ i} : Finset I) = {φ j}
    simp only [singleton_inj,a.uniq p q]
  · intro i p
    rw [inkAt,card_at p]
    change Ledger.Patch _ _ _ (Display.leafStore F i i) _
    rw [Display.leaf_eq]
    have y := Ledger.source (F:=F) ι (φ i) (n:=capacity v-1)
      (by have := a.pos;unfold capacity;omega)
    rw [a.inverse i p] at y
    exact y
  · intro i _ t;cases t
  · intro i _ _ _ _ t;cases t
  intro i _ t;cases t

end NR15.Root.Board.Begin
