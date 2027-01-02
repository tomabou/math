import NR15.Flag.OrderedSegment

/-! The actual gate outputs are monochromatic and localized.
One family of heavy readings works for all grades. -/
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

namespace Segment
variable (h : Segment o stem v hub arm s E G)
include h

omit h in
theorem away (a : hub ∈ E) {i : N} (n : i ∉ E) :
    coord F i (axis F hub) = 0 := by
  have t : i ≠ hub := fun e => n (e ▸ a)
  simp [coord,axis,t]

theorem local_output (i : J) (a : Choice o) :
    Heavy.update A start hub (used stem v a) (arm i) ∈ zone F E := by
  apply zone_iff.mpr
  intro k p
  by_contra n
  have q (i : C) : coord F k (v i) = 0 :=
    by_contradiction fun d => n (zone_iff.mp (h.wing i) k d).1
  have z : coord F k (arm i) = 0 :=
    by_contradiction fun d => n (zone_iff.mp (h.local_arm i) k d)
  have b := Heavy.project A start hub (used stem v a) (arm i)
    (coord F k) (away h.plain.1 n) (Heavy.kills (fun i => away (h.pivot i).1 n) q a)
  rw [z,mul_zero] at b
  exact p b

theorem local_test (a : Choice o) :
    test A start (used stem v a) ∈ zone F E := by
  apply zone_iff.mpr
  intro k p
  by_contra n
  have q (i : C) : coord F k (v i) = 0 :=
    by_contradiction fun d => n (zone_iff.mp (h.wing i) k d).1
  exact p (Heavy.project_zero A start _ (coord F k)
    (Heavy.kills (fun i => away (h.pivot i).1 n) q a))

theorem colorable
    (p : Wedge.Priced 0 s 0 t start start) (c : Compatible 0 s A A) :
    ∃ l : Legs A start hub o stem v arm, ∀ r,
      Color l (zone F (shaded E s r)) (mask F (shaded E s r)) := by
  choose f z q g u w d using h.color_read
  let l : Legs A start hub o stem v arm :=
    ⟨f,u,w,fun i j a => Heavy.project _ _ _ _ _ _ (z i) (Heavy.kills (q i) (g i) a)⟩

  refine ⟨l,fun r => ⟨fun _ => on_zone,fun i n => ?_,fun i => d i r,?_⟩⟩
  · exact shade_off (h.colors i) (h.local_arm i) n
  intro i a
  let b := Heavy.update A start hub (used stem v a) (arm i)
  by_cases e : b ∈ zone F (shaded E s r)
  · exact Or.inl (on_zone.mp e)
  exact Or.inr (shade_off (heavy_grade h.paints a (h.colors i) p c)
    (h.local_output i a) e)

end Segment
end NR15.Flag.Ordered
