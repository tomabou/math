import NR15.Root.PileArms

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

open Display Hall Pipe Carrier
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
    {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ}
    {e : ℕ → Role I F} {B C : Gate.Board} {D : Port.Factors F} {z z' : Notes F}
    {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
    {Y Y' : Cards F} {mask : Mem Bool}

theorem rebuild_lit (s : Illuminated K h ρ S U R V H e) (q : S ∪ U ⊆ W)
    (size : ∀ i ∈ R, i < Gate.extent B)
    (layout : Layout B Y t b)
    (pl : Panel ι χ m z e H (V ∩ H) r B)
    (la : Labels ι χ m e H r B Y)
    (ready : ∀ i ∈ Gate.rows B, Gate.expiry B i = b)
    (raw : Gate.rows B = plus r H) :
    Packed K h ρ S U W R V H e ι χ m r z B Y t b (rebuild B Y) := by
  have p : Snapshot ι χ m z e H V r B Y (Gate.extent B) t := by
    refine ⟨pl,la,?_,⟨?_,?_⟩,?_,le_rfl,layout.short⟩
    · intro i
      rw [←raw,Gate.existsAt_iff]
      exact ⟨And.left,fun h => ⟨h,layout.born _ h,by rw [ready i h]; exact layout.valid⟩⟩
    · rw [←raw]; exact sdiff_subset
    · intro _ _ i u
      rw [←raw]
      exact (Gate.existsAt_iff.mp (Gate.gate_iff.mp u).2.2).1
    intro i c
    exact (Gate.row.mp (pl.active c)).1
  exact packed ⟨s.surface,q,size,layout,p,p.whole (Display.ground s.surface q) raw⟩ (lit_armed s) raw

end NR15.Root.Pile
