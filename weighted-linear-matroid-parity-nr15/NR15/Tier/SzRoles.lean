import NR15.Tier.SzBarrier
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
variable {d₀ : ℕ} {fire : Prop}

theorem Outer.points (t : Outer R color h i j) (g : Guide E) :
    g.point j = g.point i := congrArg g.pin t.right

theorem Outer.falls (t : Outer R color h i j) (g : Guide E)
    (q : ¬E.full (R.ofAxis i)) (u : ¬ E.dark (R.ofAxis i)) :
    g.active i ∧ g.velocity j = 1 ∧ g.vec i = axis F i ∧ g.vec j = axis F j := by
  have p : g.active i := by rw [Guide.active,ite_eq_right q,t.left];exact ⟨u,rfl⟩
  have a : ¬g.active j := by
    rw [Guide.active,t.right,ite_eq_right q,t.left]
    exact fun e => t.diff e.2.symm
  exact ⟨p,by rw [Guide.velocity,ite_eq_right a,t.right,ite_eq_right u],
    g.trivial_vec q,g.trivial_vec (by rw [t.right];exact q)⟩

theorem Outer.grows (t : Outer R color h i j) (u : Core g color h)
    (w : g.point i ≠ g.point h) (q : E.full (R.ofAxis i)) :
    g.active j ∧ g.velocity i = 1 ∧ g.vec i = axis F i ∧
      g.vec j = axis F j - g.coeff j • axis F i := by
  have p := t.old_pin u.visible u.prefer (u.solo i w) q
  have a : g.active j := by rw [Guide.active,t.right,ite_eq_left q,t.points,p];exact t.diff.symm
  have b : ¬g.active i := by rw [Guide.active,ite_eq_left q,p];simp
  exact ⟨a,by rw [Guide.velocity,ite_eq_right b,ite_eq_right (fun d => E.inactive d q)],
    by simp [Guide.vec,Guide.coeff,p],by rw [Guide.vec,t.points,p]⟩

structure Hand (g : Guide E) (h i j : I) (x : F) : Prop where
  away : g.point i ≠ h
  pair : g.point j = g.point i
  fall : g.active i
  rise : g.velocity j = 1
  one : g.vec i = axis F i - x • axis F j
  two : g.vec j = axis F j

theorem Handle.hand (a : Handle R color h (some (i,j))) (u : Core g color h)
    (b : g.point h = h) : Hand g h i j 0 ∨ Hand g h j i (g.coeff j) := by
  cases a with
  | through _ _ t _ z d =>
    have l := Handle.lit d
    have w : g.point i ≠ h := fun e => l.elim (fun y => y (u.quiet b z e))
      (fun y => y (u.quiet b z ((t.points g).trans e)))
    by_cases e : E.full (R.ofAxis i)
    · obtain ⟨c,r,v,y⟩ := t.grows u (by rw [b];exact w) e
      exact .inr ⟨by rw [t.points];exact w,(t.points g).symm,c,r,y,v⟩
    obtain ⟨c,r,v,y⟩ := t.falls g e (fun e => l.elim (fun p => p (E.initial _ e))
      (fun p => p (E.initial _ (by rw [t.right];exact e))))
    exact .inl ⟨w,t.points g,c,r,by rw [zero_smul,sub_zero];exact v,y⟩

end NR15.Petal
