import NR15.Flag.OrderedZone

/-! A local separation interface in the true ambient axis set.
Dual readings can be chosen on the heavy legs of just one color. -/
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

structure Segment (o : C → H) (stem : H → N) (v : C → N → F)
    (hub : N) (arm : J → N → F) (s : N → ℤ) (E G : Set N) : Prop where
  inside : G ⊆ E
  plain : hub ∈ E \ G
  pivot : ∀ i, stem (o i) ∈ E \ G
  wing : ∀ i, v i ∈ zone F (E \ G)
  left : ∀ i, arm i ∈ zone F G
  paints : ∀ i, mono s (v i)
  colors : ∀ i, mono s (arm i)
  free : LinearIndependent F arm

namespace Segment
variable (h : Segment o stem v hub arm s E G)
include h

theorem local_arm (i : J) : arm i ∈ zone F E :=
  individual h.inside (h.left i)

theorem on_color {i : J} {u : ℤ} (e : arm i ∈ zone F (shaded E s u)) :
    arm i ∈ zone F (shaded G s u) :=
  shaded_iff.mpr ⟨h.left i,(shaded_iff.mp e).2⟩

theorem color_read (i : J) :
    ∃ f : Dual F (N → F), f (axis F hub) = 0 ∧
      (∀ k, f (axis F (stem (o k))) = 0) ∧ (∀ k, f (v k) = 0) ∧
      f (arm i) = 1 ∧ (∀ j, j ≠ i → f (arm j) = 0) ∧
      (∀ r, arm i ∈ zone F (shaded E s r) →
        ∀ x, f (mask F (shaded E s r) x) = f x) := by
  let y := Classical.choose (h.colors i)
  let P := shaded G s y
  let φ := mask F P
  obtain ⟨g,z,k⟩ := outside ((linearIndependent_iff_notMem_span.mp h.free) i)
  have q : arm i ∈ zone F P := shaded_iff.mpr ⟨h.left i,(h.colors i).choose_spec⟩
  have skip (t : N) (ne : t ∉ G) : φ (axis F t) = 0 :=
    (mask_axis _ _).trans (ite_eq_right (fun e => ne e.1))
  refine ⟨(g (arm i))⁻¹ • g.comp φ,?_,?_,?_,?_,?_,?_⟩

  · simp [skip _ h.plain.2]
  · intro k
    simp [skip _ (h.pivot k).2]
  · intro a
    have q : φ (v a) = 0 :=
      mask_off fun x n b => (zone_iff.mp (h.wing a) x n).2 b.1
    simp [q]
  · have w : φ (arm i) = arm i := on_zone.mp q
    simp [w,z]
  · intro j n
    have u : g (arm j) = 0 := k _ (subset_span ⟨j,⟨Set.mem_univ _,n⟩,rfl⟩)
    rcases em (arm j ∈ zone F P) with w|w
    · have d : φ (arm j) = arm j := on_zone.mp w
      simp [d,u]
    have d : φ (arm j) = 0 := shade_off (h.colors j) (h.left j) w
    simp [d]
  intro r w x
  obtain ⟨a,e⟩ := Function.ne_iff.mp (h.free.ne_zero i)
  have eq : y = r := ((shaded_iff.mp q).2 a e).symm.trans ((shaded_iff.mp w).2 a e)
  have sub : P ⊆ shaded E s r := fun i b => ⟨h.inside b.1,b.2.trans eq⟩
  simp [φ,pass sub]

end Segment
end NR15.Flag.Ordered
