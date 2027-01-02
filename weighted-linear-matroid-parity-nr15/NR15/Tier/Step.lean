import NR15.Tier.Choices

/-! A branch contracts one product, shears it and focuses it onto its
new stem. An ordered basis on the ordinary odd outputs therefore gives
a book on the restored physical supports. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Tree
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
open Finset Submodule
variable {F I C L H : Type} [Field F] [DecidableEq I] [DecidableEq L]
  {o : C → H} {stem : H → I} {v : C → I → F} {label : C → Finset L}
  {r : C → ℤ} {Q : H → Tagged F I L} {T : Set H}
  {P : Tagged F I L} {M : Channel F I →ₗ[F] Channel F I} {j : I}

structure Step (Q : H → Tagged F I L) (T : Set H) (P : Tagged F I L)
    (M : Channel F I →ₗ[F] Channel F I) (j : I) : Prop where
  blank : ∀ {w b x y}, P ∅ w b x y → y = 1
  pure : ∀ {J w b x y}, P J w b x y → J ≠ ∅ →
    spoke F j (response (coord F j) y) = y
  send : ∀ {J w b x y}, Use Q T J w b x y → ∃ a d u, P J a d u (M y)
  back : ∀ {J a d u v}, P J a d u v → ∃ w b x y, Use Q T J w b x y ∧ v = M y

def readAt (j : I) (M : Channel F I →ₗ[F] Channel F I) :=
  (response (coord F j)).comp M

def family (M : Channel F I →ₗ[F] Channel F I) (j : I) (o : C → H)
    (u : C → Channel F I) : Choice o → I → F :=
  readAt j M ∘ product u

section
variable [DecidableEq C]
  (step : Step Q T P M j) (cover : Covers Q T o (letter o stem v) r)
  (emit : Emits Q T o (letter o stem v) r label)

include step emit in
theorem Step.actual (a : Choice o) :
    ∃ c : F, c ≠ 0 ∧ ∃ w b x, P (members label a) w b x
       (M (c • product (letter o stem v) a)) := by
  obtain ⟨_,c,h,w,b,x,u⟩ := emit.chosen a
  exact ⟨c,h,step.send u⟩

include step emit in
theorem Step.readable (a : Choice o) (e : family M j o (letter o stem v) a ≠ 0) :
    members label a ≠ ∅ ∧ ∃ t : F, t ≠ 0 ∧ ∃ w b x,
      P (members label a) w b x (t • spoke F j (family M j o (letter o stem v) a)) := by
  obtain ⟨c,h,w,b,x,m⟩ := step.actual emit a
  rw [map_smul] at m
  have ne : members label a ≠ ∅ := by
    intro n
    rw [n] at m
    have q := congrArg (response (coord F j)) (step.blank m)
    rw [map_smul] at q
    have z : response (coord F j) (1 : Channel F I) = 0 := by simp [response]
    rw [z] at q
    exact e ((smul_eq_zero.mp q).resolve_left h)
  refine ⟨ne,c,h,w,b,x,?_⟩
  have q := step.pure m ne
  rw [map_smul,map_smul] at q
  change P _ _ _ _ (c • spoke F j (response (coord F j) (M _)))
  rwa [q]

include step cover in
theorem Step.covered {J : Finset L} {w b : ℤ} {x y : Channel F I} (s : P J w b x y) :
    response (coord F j) y ∈ above F (family M j o (letter o stem v)) (amount r) J.card := by
  obtain ⟨a,d,u,v',m,rfl⟩ := step.back s
  exact above_of_runs (readAt j M) (cover.expand (Set.Subset.refl _) m)

variable {A : Type} {index : A → Choice o} {y : A → I → F}

include step emit cover in
theorem Step.book
    (tiers : Tiers F (family M j o (letter o stem v)) (amount r) index)
    (scale : ∀ i, ∃ c : F, c ≠ 0 ∧ y i = c • family M j o (letter o stem v) (index i)) :
    Book P j y (members label ∘ index) := by
  let u := family M j o (letter o stem v)
  have ne (i) : u (index i) ≠ 0 := tiers.independent.ne_zero i
  choose c hc eq using scale
  have dist : labelCost (members label ∘ index) = amount r ∘ index :=
    funext fun i => (emit.chosen (index i)).1.symm
  refine ⟨fun i => (step.readable emit (index i) (ne i)).1,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨t,p,w,b,x,m⟩ := (step.readable emit (index i) (ne i)).2
    exact ⟨t/c i,div_ne_zero p (hc i),w,b,x,by
      rw [eq,map_smul,smul_smul,div_mul_cancel₀ _ (hc i)];exact m⟩
  · intro i
    rw [eq,Pi.smul_apply]
    change c i • response (coord F j) (M _) j = 0
    rw [response_zero,smul_zero]
  · rw [show y = fun i => c i • (u ∘ index) i from funext eq]
    exact tiers.independent.units_smul fun i => Units.mk0 (c i) (hc i)
  · intro J w b x y' q
    rw [dist,above_of_rescale F (u := y) (v := u ∘ index) (fun i => ⟨c i,hc i,eq i⟩),tiers.complete]
    exact step.covered cover q

end
end NR15.Tier.Tree
