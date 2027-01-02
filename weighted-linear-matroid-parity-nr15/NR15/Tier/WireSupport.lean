import NR15.Tier.WireBases

/-! The external map is invertible and local to top pins. It
preserves the side of every coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ} {A B : Matrix I I F} {root : I → I} {u : I → I → F}
  {Z : FieldBook F I E V} {P : I → V} {R S : I → V → F}

theorem extend_comp {X Y W : Type} [Fintype X] [DecidableEq X]
    [AddCommGroup Y] [Module F Y] [AddCommGroup W] [Module F W]
    {v : X → Y} {w : X → W} {L : Y →ₗ[F] W}
    (e : ∀ i, w i = L (v i)) :
    extend w = L.comp (extend v) := by
  apply (Pi.basisFun F _).ext
  intro i
  rw [Pi.basisFun_apply]
  change extend w (axis F i) = L (extend v (axis F i))
  rw [extend_axis,extend_axis,e]

theorem Lifted.injective (s : Solution Z S) (b : Simple Z) (w : Lifted Z root A u P R)
    (d : Fin h ≃ E) (y : Function.Surjective (extend (F:=F) u)) :
    Function.Injective (extend (F:=F) (view P S)) := by
  rw [extend_comp (w.read s b d)] at y
  apply LinearMap.injective_iff_surjective.mpr
  exact Function.Surjective.of_comp (show Function.Surjective
    ((extend (F:=F) (view P S)) ∘ (extend (F:=F) (primary Z R))) from y)

theorem onto {n : ℕ} {a root : Fin n → Fin n} {s p : Fin n → ℤ}
    {A B : Matrix (Fin n) (Fin n) F} {b : Fin n → Front.Pile F}
    {u : Fin n → Fin n → F} (m : Settlement A root s p b a B u) :
    Function.Surjective (extend (F:=F) u) := by
  by_cases y : ∀ i, (b i).2.1 = 0
  · have e : u = axis F := by
      funext i
      cases m.view.here i with
      | leaf _ _ _ _ q => exact q _ rfl
      | node _ _ _ q =>
        have v := q.exists_at i rfl
        rw [y] at v
        omega
    rw [e]
    exact fun x => ⟨x,columns x⟩
  obtain ⟨i,ne⟩ := not_forall.mp y
  obtain ⟨d,Q,t,z⟩ := m.find ne
  obtain ⟨v,b,e⟩ := m.map_prior z
  have c : PlateUse.scalar a (a i) d (a i) = 0 := by
    simp [PlateUse.scalar,replacePart,z.fixed,z.info.pinned]
  have g := onto b
  have r (k) : u k = rebase (a i) (wiredPivot (a i) (PlateUse.scalar a (a i) d)) (v k) := by
    rw [rebase_eq,e]
  rw [extend_comp r,LinearMap.coe_comp]
  apply Function.Surjective.comp _ g
  intro x
  refine ⟨act (a i) (-(PlateUse.scalar a (a i) d)) x,?_⟩
  rw [rebase_eq]
  simpa using reverse (show (-(PlateUse.scalar a (a i) d)) (a i) = 0 by simp [c]) x
termination_by mass b
decreasing_by exact z.less

theorem Solution.support {Y : Type} (s : Solution Z S) (b : Simple Z) (d : Fin h ≃ E)
    (g : V → Y)
    (m : ∀ e x y, Z.mat (Z.names.extra e true) x ≠ 0 → Z.mat (Z.names.extra e true) y ≠ 0 →
      g x = g y) (i : I) (x : V) (n : S i x ≠ 0) :
    g x = g (Z.names.first i) := by
  let v := fun y => if g y = g (Z.names.first i) then S i y else 0
  have clean : Clean Z v := by
    constructor
    · intro e
      simp [v,(s.clean i).1 e]
    intro e
    by_cases p : ∃ w, Z.mat (Z.names.extra e true) w ≠ 0 ∧ g w = g (Z.names.first i)
    · obtain ⟨w,l,r⟩ := p
      rw [← (s.clean i).2 e]
      apply sum_congr rfl
      intro y _
      by_cases u : Z.mat (Z.names.extra e true) y = 0
      · exact (mul_eq_zero_of_left u _).trans (mul_eq_zero_of_left u _).symm
      exact congrArg (_ * ·) (ite_eq_left ((m e y w u l).trans r))
    apply sum_eq_zero
    intro y _
    by_cases u : Z.mat (Z.names.extra e true) y = 0
    · exact mul_eq_zero_of_left u _
    exact mul_eq_zero_of_right _ (ite_eq_right (fun l => p ⟨y,u,l⟩))
  have first : S i ∘ Z.names.first = v ∘ Z.names.first := by
    funext k
    by_cases l : k = i
    · subst k; simp [v]
    have z : S i (Z.names.first k) = 0 := (congrFun (s.basis i) k).trans (by simp [axis,l])
    simp [v,z]
  have u := unique d b (s.clean i) clean first
  by_contra e
  exact n ((congrFun u x).trans (ite_eq_right e))

end NR15.Tier.Wire
