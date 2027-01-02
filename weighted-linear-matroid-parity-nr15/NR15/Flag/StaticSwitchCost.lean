import NR15.Flag.StaticSwitch

/-! The rank budget works for the full correction list and for
the sublist that may change a black column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


open Roster
variable {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {H : Finset I} {χ : I → Bool} {cost : I → ℤ}
    {e : I → ℕ} {a : ℕ} {q : I → I → F}
    {z : Roster.Sheet F} {key : J → ℕ}

namespace Linked
variable [Nonempty J] (l : Linked z e H w tip ord key pos)
    (g : Wires.Honors K h f ρ H e χ cost a w z.2.1 q z.2.2)
    {v : J}
local notation "c" => braid l g


open Pf.Tag.Setting

theorem sources (P : Bool → Prop) :
    #((range (c).stack.1).filter fun i => P (χ (tip ((c).route.entry i)))) ≤
    #(univ.filter fun a => a ∉ H ∧ P (χ a)) := by
  let J₀ := Fin (c).stack.1
  let V := zone F {a | a ∉ H ∧ P (χ a)}
  let R := (c).route
  let pre := fun i : J₀ => priorSpan w (pos (R.entry i.val))
  let extra := fun i : J₀ => R.correction i.val
  let aft := fun i : J₀ => pre i ⊔ span F {extra i}
  let paid := fun i : ℕ => P (χ (tip (R.entry i)))
  have fee (i : J₀) : slices (pre i) V + (if paid i.val then 1 else 0) ≤ slices (aft i) V := by
    apply counted le_sup_left
    intro m
    refine ⟨extra i,(le_sup_right : span F {extra i} ≤ aft i) (subset_span (Set.mem_singleton _)),?_,
      (R.present _ i.isLt).visible⟩
    apply zone_iff.mpr
    intro a b
    have u := l.present ((c).entries.bounds _ i.isLt)
    exact ⟨fun x => b (g.other _ (l.set _) u a x),by
      rw [g.color _ (l.set _) u a b]; exact m⟩
  have next (i j : J₀) (d : i.val < j.val) : slices (aft i) V ≤ slices (pre j) V := by
    apply slices_le
    refine sup_le (earlier_le (l.rise _ _ ((c).ordered _ _ ((c).entries.lt d j.isLt)
      ((c).entries.bounds _ j.isLt))).le) ?_
    apply span_le.mpr
    rintro y (rfl : y = extra i)
    exact l.spent g d j.isLt
  have e := height_count Fin.val Fin.val_injective _ _ (fun i : J₀ => if paid i.val then 1 else 0) (finrank F V) fee next univ
    (fun _ _ => Submodule.finrank_mono inf_le_right)
  have k := e.trans (zone_bound F {a | a ∉ H ∧ P (χ a)})
  rw [Fin.sum_univ_eq_sum_range (fun i => if paid i then (1:ℕ) else 0)] at k
  simpa only [← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id, Set.mem_ofPred_eq,paid,R] using k

end Linked
end NR15.Flag.Ordered.TF
