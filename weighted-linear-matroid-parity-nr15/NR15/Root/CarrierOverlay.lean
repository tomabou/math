import NR15.Root.CarrierDone

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Carrier
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Vault Wires
variable {X F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {l m n j k a : ℕ} {s : Stack} {T : Finset ℕ}
    {A B : Mem F} {y : Wires.Result F} {v : Wires.Schedule F}
variable {S U Q : Finset I} {e : I → ℕ} {χ : I → Bool}
    {W : Flag.Sequence I F} {h : I → I} {K : Matrix I I F}
    {α : Bool} {f g : I → F} {ρ : I → ℕ} {Z : ℕ}
variable {U₀ V₀ : Grid F} {q p : ℕ} {d : Port.Factors F}
variable {C : Mem (ℕ × Wires.Result F)} {h₀ : ℕ → Finset I → Prop} {r t : ℕ}
variable {z : Notes F} {doA : Bool}

open Port
def panel (m n : ℕ) (z : Notes F) :=
  tab (fun _ => 0) (m+n) (fun i =>
    if i < m then z.2.1 i else store (fun _ => 0) i 1)

def overlay (m n : ℕ) (d : Factors F) (z : Notes F) : Factors F :=
  ((width d,panel m n z),tab (fun _ => 0) m (Port.left d),z.2.2)

abbrev Args (F : Type) := (ℕ × ℕ) × Port.Factors F × Notes F

theorem quick_overlay :
    Quick F (fun x : Args F => x.1.1+x.1.2)
      (fun x => overlay x.1.1 x.1.2 x.2.1 x.2.2) := by
  refine Quick.pair (Quick.pair (Quick.fixed _ (by circuit)) ?_)
    (Quick.pair ?_ (Quick.fixed _ (by circuit)))
  · exact Index.tabQuick (by circuit) (by circuit)
      (show Fixed F (fun x : Args F × ℕ =>
        if x.2 < x.1.1.1 then x.1.2.2.2.1 x.2 else store (fun _ => 0) x.2 1) by circuit)
  exact Paid.mono (Index.tabQuick (show Fixed F (fun x : Args F => x.1.1) by circuit)
      (show Fixed F (fun _ : Args F => fun _ => (0:F)) by circuit)
      (show Fixed F (fun x : Args F × ℕ => Port.left x.1.2.1 x.2) by circuit))
    (by intro x; simp)

theorem at_virtual (u : m ≤ k) (v : k < m+n) :
    access (overlay m n d z) k j = if j = k then 1 else 0 := by
  have e : Port.left (overlay m n d z) k = fun _ => 0 := tab_out _ _ u
  have x : Port.base (overlay m n d z) k = store (fun _ => 0) k 1 := by
    rw [Port.base,overlay]
    dsimp only
    rw [panel,tab_in _ _ v,ite_eq_right (not_lt.mpr u)]
  rw [access,x,dot]
  simp only [e,zero_mul,sum_const_zero,sub_zero]
  split
  next h => rw [h,store_same]
  next h => rw [store_other _ _ h]

theorem at_physical (u : k < m) :
    access (overlay m n d z) k j = z.2.1 k j -
      dot (Port.left d) z.2.2 (width d) k j := by
  have e : Port.left (overlay m n d z) k = Port.left d k := tab_in _ _ u
  have x : Port.base (overlay m n d z) k = z.2.1 k := by
    rw [Port.base,overlay]
    dsimp only
    rw [panel,tab_in _ _ (show k < m+n by omega),ite_eq_left u]
  rw [access,x,dot]
  simp only [e]; rfl

end NR15.Root.Carrier
