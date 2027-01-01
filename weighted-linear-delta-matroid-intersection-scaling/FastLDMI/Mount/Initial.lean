import FastLDMI.Mount.Basic

/-! # Connecting the scaling seed to the realized forest -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Mount.Cert
open Numeric Entry Distance Arbor Polar
noncomputable section
variable {T W I K : Type} [DecidableEq W] [DecidableEq T] [DecidableEq I] [Field K]
  [Fintype T] [Fintype I]
  {S : Initial T W I K} {l : ℤ} {F : Finset I → Prop} {c : I → ℤ} {g : ℤ}

omit [DecidableEq W] [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K] in
theorem grid (S : Initial T W I K) (t : Finset T) :
    Grid (twice S.tree) t (distances S) :=
  ⟨fun _ => genuine ..,fun _ _ => Tree.metric_self _ _⟩

variable (a : S.Cert F c g)
include a

omit [DecidableEq W] [DecidableEq T] [DecidableEq I] in
theorem fixed_site (i : Axes T I) : S.tree.place S.site i ∈ S.tree.verts :=
  (a.shape.append a.sites).placed i

omit [DecidableEq W] [DecidableEq T] [DecidableEq I] in
theorem metric (i j : Axes T I) :
    dist (twice S.tree) (sites _ (distances S) i) (sites _ (distances S) j) =
      2*S.tree.metric (S.tree.place S.site i) (S.tree.place S.site j) := by
  let F := twice S.tree
  let u := S.tree.place S.site
  have h : u i ∈ F.verts := fixed_site a i
  refine ((genuine F (u i)).anchor (genuine F (u j)) h (F.metric_self _)).trans ?_
  rw [comm,twice_metric]

omit [DecidableEq W] in
theorem placed : Placed (sites (twice S.tree) (distances S)) (fare _) (start S).toBed := by
  constructor
  · intro i
    unfold sites
    change point _ ((twice S.tree).metric (S.tree.place S.site (head i))) = point _ _
    rw [Mount.same]; rfl
  intro i j n
  have v : S.mat i j ≠ 0 := by
    intro h; exact n (by simp [start,materialize,contact,h])
  have q := a.safe i j v
  unfold fare
  rw [metric a]
  change _ ≤ 2*S.prices i + 2*S.prices j
  omega

theorem setUp (l : ℤ) : SetUp S.tree (S.face l c).chart (distances S) (start S) := by
  refine ⟨⟨1,twice_shape a.shape,a.alt,grid _ _,forest a l,placed a⟩,?_⟩
  intro i _
  change 2 * S.prices (inl i) = -(2 * -S.prices (inl i))
  omega

theorem models (l : ℤ) : (forest a l).toSurface.layout.Models (S.face l c).chart :=
  (forest a l).toSurface.models a.alt (setUp a l).price

end
end FastLDMI.Mount.Cert
