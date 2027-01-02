import NR15.Flag.OrderedShort

/-! Priority constraints suffice for the colorwise dimension charge
also for an order with interleaved side columns. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open Pf.Tag.Setting NR53.Wedge.Recover NR15.Root.Tags
variable {s : N → ℤ} {r t u : ℤ} {Y : Channel F N} {a : Choice o}

variable {E G L : Set N}
open Submodule

variable {l : Legs A start hub o stem v arm}
    {paint : J → ℤ} {b : Choice o}
local notation "V" => fun r => zone F (shaded E s r)
local notation "D" => special l order

open NR15.Tier
variable {I K : Type} [LinearOrder K] {trial : I → N → F}
  {key : I → K} {slot : J → Choice o → I} {cols : J → N → F} {B : Type} {w : B → N → F} {src : B → I} {rank : B → ℕ} {ord : I → I → Prop}
  {pos : J → B} {side : J → Choice o}
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

local notation "Q" => gate A start hub o stem v arm order
local notation "P" => fun i => high F w rank (pos i)

variable [Fintype B] [Fintype J]

namespace Focused
variable (h : Focused l order trial slot ord src w rank pos side)
    (c : Certified l s E G paint)
include h c
local notation "D₁" => ordinary l order s E paint

theorem excess (inj : Function.Injective order)
    (q : ∀ i, D₁ i → Simple l order (V (paint i)) i (cols i)) (r : ℤ) :
    #((shaded_rows (shorten w pos D₁ cols) (shaded E s r)).filter
      (fun u => ¬ marked pos D₁ u)) ≤
        3 * count (shaded (E \ G) s r) := by
  let S := shaded_rows (shorten w pos D₁ cols) (shaded E s r)
  let R₁ := univ.filter (fun i => paint i = r)
  let keep := fun i => D₁ i
  let saved := marked pos keep
  have good : #(R₁.filter keep) ≤ #(S.filter saved) := by
    apply card_le_card_of_injOn pos _ h.uniq.injOn
    intro i t
    obtain ⟨m,e⟩ := mem_filter.mp t
    have k := (q i e).placed
    rw [(mem_filter.mp m).2] at k
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,i,rfl,e⟩
    rw [shorten_keep h.uniq e]
    exact k

  have bad : #(R₁.filter (fun i => ¬keep i)) ≤ 2 * count (shaded (E \ G) s r) := by
    unfold R₁ keep
    rw [Finset.filter_filter]
    exact c.bound inj r

  have z : #S ≤ count (shaded G s r) + count (shaded (E \ G) s r) := by
    have e : shaded E s r \ shaded G s r = shaded (E \ G) s r := by
      ext i
      simp [shaded]
      tauto
    have a := rows_count (h.keep q).indep (shaded E s r)
    rwa [count_add (E:=shaded E s r) (G:=shaded G s r)
      (fun _ p => ⟨c.area.inside p.1,p.2⟩),e] at a
  have m : count (shaded G s r) ≤ #R₁ := by
    apply le_trans (c.area.arm_count c.full r)
    apply card_le_card
    intro i z
    obtain ⟨k,u⟩ := Function.ne_iff.mp (c.area.free.ne_zero i)
    have g := (shaded_iff.mp (mem_filter.mp z).2).2
    exact mem_filter.mpr ⟨mem_univ _,(c.grad i k u).symm.trans (g k u)⟩
  have p := card_filter_add_card_filter_not (s:=R₁) keep
  have t := card_filter_add_card_filter_not (s:=S) saved
  change #(S.filter (fun i => ¬ saved i)) ≤ _
  omega

end Focused
end NR15.Flag.Ordered

