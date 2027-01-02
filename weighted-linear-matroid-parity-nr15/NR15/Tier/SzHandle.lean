import NR15.Tier.SzRay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}

inductive Handle (R : Hubs D H) (color : I → Bool) (h : I) :
    Option (I × I) → Prop
  | direct (u : D.c h ≠ 0) : Handle R color h none
  | through (i j : I) (a : Outer R color h i j) (b : color h = true)
      (z : D.c h = 0) (d : slope D.c (D.B h) i j ≠ 0) :
      Handle R color h (some (i,j))

theorem Handle.start (u : Core g color h) (n : Range R color h)
    (y : InCore R h k) (o : k ≠ h) (e : g.point h = h) :
    ∃ σ, Handle R color h σ := by
  rcases u.choice n y o e with d|⟨a,b,i,j,t,m,z⟩
  · exact ⟨none,.direct d⟩
  exact ⟨_,.through _ _ t b a z⟩

theorem Handle.ne (q : Handle R color h σ) : measure σ D.B D.c h ≠ 0 := by
  cases q with
  | direct u => exact u
  | through _ _ _ _ _ d => exact d

theorem Handle.lit (d : slope D.c (D.B h) i j ≠ 0) :
    D.c i ≠ 0 ∨ D.c j ≠ 0 := by
  by_contra! w
  exact d (by simp [slope,w])

theorem Handle.access (q : Handle R color h σ)
    (u : Core g color h) (n : Range R color h) (s : Scene R B c p α)
    (a : g.point h ≠ h → color (g.point h) ≠ color h) :
    g.point h = h ↔ (σ = none ∨ Check R color h (flash σ B c p h)) := by
  rw [← lift_factor s q.ne]
  cases q with
  | direct l => exact iff_of_true (u.direct l a).pin (.inl rfl)
  | through i j t _ z d =>
    rw [or_iff_right (by simp)]
    exact u.stays n z a t.toTwin (Handle.lit d) d

theorem Handle.pinned (q : Handle R color h σ)
    (u : Core g color h) (s : Scene R B c p α)
    (a : g.point h = h) : Held g color h (flash σ B c p h) := by
  rw [← lift_factor s q.ne]
  cases q with
  | direct l => exact u.direct l (fun x => (x a).elim)
  | through i j t _ z d => exact u.indirect a z t.toTwin (Handle.lit d) d

theorem Handle.bound (q : Handle R color h σ) (s : Scene R B c p α)
    (y : measure σ B c k ≠ 0) : p h ≤ p k := by
  have a := (lift_measure s q.ne).1
  have b := slope_slack s y
  omega

theorem Handle.retain (q : Handle R color h σ) (s : Scene R B c p α)
    (u : Core g color h) (a : g.point h = h)
    (e : g.point k = h) : g.coeff k = flash σ B c p h k :=
  (q.pinned u s a).values _ e

end NR15.Petal
