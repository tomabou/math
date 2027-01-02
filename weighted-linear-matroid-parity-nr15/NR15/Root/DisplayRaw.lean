import NR15.Root.DisplayFirm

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
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable (u₀ : Span B Y z C Y' z' t m)
include u₀

omit u₀ in
theorem same_value {A₀ A₁ A₂ : Columns F}
    (u : Pipe.Table H V r A₀ A₁) (v : Pipe.Table H V r A₀ A₂)
    (d : i ∈ plus r V) (a : j ∈ plus r H) : A₁ i j = A₂ i j := by
  have f (k : ℕ) (d : k ∈ V) : A₁ k j = A₂ k j := by
    rcases mem_plus.mp a with p|⟨m,p,rfl⟩
    · by_cases h : r j = j
      · have c := (u.flow k d).copy j p
        have b := (v.flow k d).copy j p
        rw [h] at c b; exact c.trans b.symm
      rw [(u.flow k d).blank j p h,(v.flow k d).blank j p h]
    rw [(u.flow k d).copy m p,(v.flow k d).copy m p]
  rcases mem_plus.mp d with p|⟨k,p,rfl⟩
  · exact f i p
  by_cases h : r k = k
  · rw [h]; exact f k p
  rcases mem_plus.mp a with q|⟨m,q,rfl⟩
  · rw [(u.wire k p h).one _ q,(v.wire k p h).one _ q]
  rw [(u.wire k p h).blank _ q,(v.wire k p h).blank _ q]

theorem Span.raw {D' : Port.Factors F}
    (b : Coherent K W ι χ m z' C)
    (g : Snapshot ι χ m z e H V r B Y (Gate.extent B) t)
    (d : Ground W e H (V ∩ H)) (p : Gate.rows B = plus r H)
    (a : Printed K W ι χ m (Gate.extent B) z D)
    (a' : Printed K W ι χ m (Gate.extent C) z' D') :
    Gate.RawAdds B D C D' := by
  refine ⟨u₀.active,u₀.cut,u₀.low,u₀.bound,u₀.short,b .refl a',fun _ u => u₀.old_hue u,
    fun _ u => u₀.old_ink u,?_,u₀.fresh,?_⟩
  · intro i y j x
    rw [u₀.family _ (Gate.sub _ y),u₀.family _ (Gate.sub _ x)]
  intro j y i x
  rw [u₀.old_axis y x]
  have h := g.credit u₀.credit
  exact same_value (h.panel.table (a'.small u₀.bound) d) (g.panel.table a d)
    (g.panel.cols.subset (mem_inter.mpr ⟨y,p.subset (Gate.sub _ y)⟩)) (p.subset x)

end NR15.Root.Display
