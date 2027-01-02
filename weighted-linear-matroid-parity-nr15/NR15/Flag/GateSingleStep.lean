import NR15.Flag.GateAdvance
import NR15.Flag.GateBare

/-! An extra level-one transition when every empty-side traversal
has output in the strict prefix and vanishes on strict inputs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}

variable {B : Set J}
local notation "D" => direct o stem v start hub arm
variable (g : (direct o stem v start hub arm).NeutralFree A)
    (h : covers A start hub o stem v arm B U)

open NR15.Root.Tags Submodule

variable {m L : ℕ} {hit after : Prop} {Y : Channel F N}

theorem unit_side (u : Y ∈ span F (terms o stem v 0)) :
    ∃ b : F, b • (1 : Channel F N) = Y := by
  apply mem_span_singleton.mp
  refine span_mono ?_ u
  rintro _ ⟨a,t,rfl⟩
  have d : a = choices o := Subtype.ext (card_eq_zero.mp (Nat.eq_zero_of_le_zero t))
  rw [d]
  simp [used,product,choices]

namespace Position
variable (p : Position o stem v start hub arm A)

structure Light : Prop where
  invisible : axis F hub ∈ p.initial
  quiet : start (axis F hub) = 0
  old : ∀ j ∈ p.old, start (arm j) = 0

def Valid (L : ℕ) := Nonempty (p.Enclosed L) ∨ (L = 1 ∧ p.Light)

theorem single (e : p.Light) (u : Y ∈ span F (terms o stem v 0)) :
    Heavy.update A start hub Y x ∈ p.initial ∧
      (x ∈ p.input → Heavy.update A start hub Y x = 0) := by
  obtain ⟨b,rfl⟩ := unit_side u
  have eq : Heavy.update A start hub (b • 1) x = b • Heavy.update A start hub 1 x := by
    change (NR15.Tier.Tree.test A start) (spoke F hub x * b • (1 : Channel F N)) = b • (NR15.Tier.Tree.test A start) (spoke F hub x * 1)
    rw [mul_smul_comm,map_smul]
  rw [eq,bare,e.quiet,zero_smul,zero_sub]
  refine ⟨p.initial.smul_mem _ (p.initial.neg_mem
    (p.initial.smul_mem _ e.invisible)),?_⟩
  have q : p.input ≤ LinearMap.ker start := by
    apply span_le.mpr
    rintro _ ⟨j,t,rfl⟩
    exact e.old _ t
  intro m
  rw [show start x = 0 from q m,zero_smul,neg_zero,smul_zero]

theorem pass
    (q : (direct o stem v start hub arm).NeutralFree A)
    (g : x ∈ span F (Set.range arm))
    (u : Y ∈ span F (terms o stem v m))
    (f : Heavy.update A start hub Y x ∈ p.initial → after)
    (w : hit → Heavy.update A start hub Y x ≠ 0)
    (d : hit → p.Valid L) :
    Advance L m hit (x ∈ p.input) after := by
  by_cases b : hit ∧ L = 1 ∧ p.Light
  · obtain ⟨h,rfl,z⟩ := b
    have r := (p.next (hit:=False) (L:=1) q g u f (fun t => t.elim) (fun t => t.elim)).advance
    refine ⟨r.keep,?_,?_⟩
    · intro _ n
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ n)
      exact f (p.single z u).1
    intro _ n a
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ n)
    exact w h ((p.single z u).2 a)
  exact (p.next q g u f w (fun a => (d a).resolve_right fun e => b ⟨a,e⟩)).advance

end Position
end NR15.Flag.Pf.Tag.Setting

