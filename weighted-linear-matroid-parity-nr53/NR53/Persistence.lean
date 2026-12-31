import NR53.Oriented
import NR53.Interval
import NR53.Leading

/-! The endpoint form excludes contacts inside a new part. All
other contacts are the transformed entries at the new zero slack. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge

section

def Guide.sign (g : Guide E) (i : I) := - g.velocity i

structure EndTime (g : Guide E) (S : Hubs C G) (B : Matrix I I F) (c : I → F)
    (p : I → ℤ) (u : ℤ) (t : ℕ) : Prop extends Oriented g S where
  scene : Scene R B c p u
  positive : 0 < t
  base : ∀ i, C.c i =
    if u + p i + (t:ℤ)*(-1+g.velocity i) = 0 then c ⬝ᵥ g.vec i else 0
  edge : ∀ i j, C.B i j =
    if g.point i ≠ g.point j ∧ p i + p j + (t:ℤ)*(g.velocity i+g.velocity j) = 0
    then g.vec i ⬝ᵥ B *ᵥ g.vec j else 0

namespace EndTime
variable (h : EndTime g S B c p u t)
include h

omit [Fintype V] in
theorem slope (e : C.B i j ≠ 0) : g.velocity i + g.velocity j ≤ 0 := by
  rw [h.edge] at e
  split at e
  next q =>
    have v := (h.scene.adapted g i j).1 e
    by_contra! b
    have y := mul_pos (show (0:ℤ) < t by exact_mod_cast h.positive) b
    omega
  · exact (e rfl).elim

omit [Fintype V] in
theorem balanced : Balanced S g.sign 1 := by
  constructor
  · intro i j e
    have v := h.slope e
    unfold Guide.sign
    omega
  · intro i _
    have v := g.possible i
    unfold Guide.sign
    omega
  · intro i
    have v := h.toOriented.balanced i
    unfold pairPrice Guide.sign
    omega

omit [Fintype V] in
theorem base_survives (e : D.c ⬝ᵥ g.vec i ≠ 0) :
    (leading C g.sign 1).c i ≠ 0 := by
  have s : g.velocity i = 1 := by
    rcases g.possible i with q|q|q
    · exact (e (g.silence (Or.inl ((g.falls i).mp q)))).elim
    · exact (e (g.silence (Or.inr ((g.waits i).mp q)))).elim
    · exact q
  rw [(h.scene.scalar g i).2] at e
  split at e
  next q =>
    simpa [leading,Guide.sign,s,h.base,q] using e
  · exact (e rfl).elim

omit [Fintype V] in
theorem carries (v : g.active i) (n : g.point i ≠ g.point j)
    (e : g.vec j ⬝ᵥ D.B *ᵥ g.vec i ≠ 0) :
    (leading C g.sign 1).B j i ≠ 0 := by
  have a := (g.falls _).mpr v
  have b : g.velocity j = 1 := by
    rw [D.form.skew,neg_ne_zero] at e
    rcases g.possible j with q|q|q
    · exact (e (g.clear v ((g.falls _).mp q) n)).elim
    · exact (e (g.dark v ((g.waits _).mp q))).elim
    · exact q
  rw [(h.scene.adapted g j i).2] at e
  split at e
  next q =>
    rw [leading_edge,h.edge]
    simpa [q,a,b,Guide.sign,Ne.symm n] using e
  · exact (e rfl).elim

end EndTime

end

/-! P.8 before the simultaneous opening. All the old active
coordinates can be prescribed simultaneously in a new response. -/
section

def Projects (A : I → Prop) (W : Submodule F (I → F)) :=
  ∀ x : I → F, ∃ y ∈ W, ∀ i, A i → y i = x i

def restrictAxes (A : I → Prop) : (I → F) →ₗ[F] (I → F) where
  toFun x i := if A i then x i else 0
  map_add' := by intro x y; ext i; split <;> simp [*]
  map_smul' := by intro a x; ext i; split <;> simp [*]

omit [DecidableEq I] in
theorem restrict_dot (A : I → Prop) (z x : I → F) :
    z ⬝ᵥ restrictAxes A x = restrictAxes A z ⬝ᵥ x := by
  apply sum_congr rfl
  intro i _
  simp [restrictAxes,ite_mul,mul_ite]

omit [DecidableEq I] in
theorem projects_iff {A : I → Prop} {W : Submodule F (I → F)} :
    Projects A W ↔ ∀ z : I → F, (∀ i, z i ≠ 0 → A i) →
      (∀ y ∈ W, z ⬝ᵥ y = 0) → z = 0 := by
  constructor
  · intro h z u q
    apply dual_zero
    intro x
    obtain ⟨y,v,d⟩ := h x
    rw [dotProduct_comm,← q y v]
    apply sum_congr rfl
    intro i _
    by_cases m : z i = 0
    · simp [m]
    · rw [d _ (u _ m)]
  · intro h x
    have r : restrictAxes A x ∈ W.map (restrictAxes A) := by
      apply submodule_test
      intro z q
      rw [restrict_dot,h (restrictAxes A z) ?_ ?_,zero_dotProduct]
      · intro i e
        by_contra n
        exact e (by simp [restrictAxes,n])
      · intro y v
        rw [← restrict_dot]
        exact q _ ⟨y,v,rfl⟩
    obtain ⟨y,b,e⟩ := r
    exact ⟨y,b,fun i d => by simpa [restrictAxes,d] using congrFun e i⟩

namespace EndTime
variable (h : EndTime g S B c p u t)
include h

omit [Fintype V] in
theorem tracks : Tracks g (leadHubs S g.sign 1) := by
  refine ⟨⟨?_,?_,fun _ => h.toOriented.star⟩,h.group,fun _ => h.base_survives,fun _ v _ => h.carries v⟩
  · intro i e
    change (if 1 + g.sign i = 0 then C.c i else 0) ≠ 0 at e
    split at e
    next m => exact h.toOriented.rises (by unfold Guide.sign at m; omega)
    · exact (e rfl).elim
  · intro i v j e
    rw [leading_edge] at e
    split at e
    next m =>
      have r := (g.falls _).mpr v
      exact h.toOriented.rises (by unfold Guide.sign at m; omega)
    · exact (e rfl).elim

theorem persistent [Fintype G] : Projects g.active (S.W univ C.c) := by
  rw [projects_iff]
  intro z m v
  have q : ∀ i, z i ≠ 0 → g.sign i = 1 :=
    fun i e => by rw [Guide.sign,(g.falls _).mpr (m _ e)]; decide
  have d := h.balanced.lift q ((S.blocks_iff ..).mpr v)
  ext i
  by_contra n
  have e := ((leadHubs S g.sign 1).blocks_iff ..).mp d _ (h.tracks.all (m i n))
  rw [dot_axis] at e
  exact n e

end EndTime

end

end NR53.Skew.Hubs
