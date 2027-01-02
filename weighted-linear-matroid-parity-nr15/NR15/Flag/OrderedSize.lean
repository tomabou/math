import NR15.Flag.OrderedAligned

/-! Counting all unsimplified columns by physical color.
After removal of principal labels of regular arms, only three times
the number of side and stem coordinates of each color can remain. -/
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


open NR15.Tier
variable {I K : Type} [LinearOrder K] {trial : I → N → F}
  {key : I → K} {slot : J → Choice o → I} {cols : J → N → F} {w : I}
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)


variable [Fintype I] [Fintype J]

def displayed (F : Type) [Field F] (trial : I → N → F) (key : I → K)
    (E : Set N) :=
  univ.filter (fun i => i ∈ greedy F trial key ∧ trial i ∈ zone F E)

theorem display_count (u : Function.Injective key) (trial : I → N → F) (E : Set N) :
    #(displayed F trial key E) ≤ count E := by
  let S := displayed F trial key E
  let f := fun i : ↥S => (⟨i.val,(mem_filter.mp i.prop).2.1⟩ : ↥(greedy F trial key))
  let x := fun i : ↥S => (⟨trial i.val,(mem_filter.mp i.prop).2.2⟩ : zone F E)
  have free : LinearIndependent F x := by
    apply LinearIndependent.of_comp (zone F E).subtype
    exact (greedy_indep F trial u).comp f fun i j e => Subtype.ext (congrArg (fun t : ↥(greedy F trial key) => t.val) e)
  have k := free.fintype_card_le_finrank.trans (zone_bound F E)
  rwa [Fintype.card_coe] at k

namespace Aligned
variable (h : Aligned l s E G paint order trial key slot a cols)
include h

theorem same (i : J) (r : ℤ) :
    arm i ∈ V r ↔ paint i = r := by
  constructor
  · intro q
    obtain ⟨k,z⟩ := Function.ne_iff.mp (h.ok.area.free.ne_zero i)
    exact (h.ok.grad i k z).symm.trans ((shaded_iff.mp q).2 k z)
  rintro rfl
  exact h.ok.arm_mem i

theorem excess (r : ℤ) :
    #((displayed F trial key (shaded E s r)).filter
      (fun w => ¬∃ i, slot i a = w ∧ ordinary l order s E paint i)) ≤
        3 * count (shaded (E \ G) s r) := by
  let D := displayed F trial key (shaded E s r)
  let R := univ.filter (fun i => paint i = r)
  let keep := fun i => ordinary l order s E paint i
  let saved := fun w => ∃ i, slot i a = w ∧ keep i
  have good : #(R.filter keep) ≤ #(D.filter saved) := by
    apply card_le_card_of_injOn (fun i => slot i a) _ h.different.injOn
    intro i t
    obtain ⟨m,e⟩ := mem_filter.mp t
    have k := h.placed i
    rw [(mem_filter.mp m).2] at k
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.principal _,k⟩,i,rfl,e⟩

  have bad : #(R.filter (fun i => ¬keep i)) ≤ 2 * count (shaded (E \ G) s r) := by
    unfold R keep
    rw [Finset.filter_filter]
    exact h.ok.bound h.inj r

  have z : #D ≤ count (shaded G s r) + count (shaded (E \ G) s r) := by
    have e : shaded E s r \ shaded G s r = shaded (E \ G) s r := by
      ext i
      simp [shaded]
      tauto
    have q := display_count h.unique trial (shaded E s r)
    rwa [count_add (E:=shaded E s r) (G:=shaded G s r)
      (fun _ p => ⟨h.ok.area.inside p.1,p.2⟩),e] at q
  have m : count (shaded G s r) ≤ #R := by
    apply le_trans (h.ok.area.arm_count h.ok.full r)
    exact card_le_card (fun i q => mem_filter.mpr ⟨mem_univ _,(h.same i r).mp (mem_filter.mp q).2⟩)
  have p := card_filter_add_card_filter_not (s:=R) keep
  have t := card_filter_add_card_filter_not (s:=D) saved
  change #(D.filter (fun i => ¬ saved i)) ≤ _
  omega

end Aligned
end NR15.Flag.Ordered
