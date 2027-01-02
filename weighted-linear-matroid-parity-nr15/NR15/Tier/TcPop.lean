import NR15.Tier.TcResize
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.TwinTree
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : ℕ}

theorem Short.down (u : Short p h S i) (w : (childAt h S j).Nonempty)
    (v : ∀ k ∈ S, 0 < (h k).2.1) :
    Short (underPrice p h i) (lower h) (childAt h S j) j := by
  cases u with
  | tall _ _ _ y => exact y _ w
  | flat a =>
    obtain ⟨k,t⟩ := w
    exact ((v k t.1).ne (a k t.1).symm).elim

theorem release (b : Forest R p h) (z : Peel R q p h P o)
    (close : ∀ i, o (R.ofAxis i) → (h i).1 = 0) :
    Forest z.hubs p z.pile := by
  intro k
  let a := R.ofAxis k.val
  let V := {i | R.ofAxis i = a}
  have u (i) (t : z.hubs.ofAxis i = k) : i ∈ V := by
    exact (z.belongs i).symm.trans (congrArg z.boss t)
  by_cases l : o a
  · have g := ((z.valid a).popped l).points
    have m : {i | z.hubs.ofAxis i = k} = childAt h V k.val := by
      ext i
      have e (w : i ∈ V) : (Pile.top (h i)).2.1 = (z.pin i).val := by
        rw [Peel.pin,show R.ofAxis i = a from w];exact g.head i w
      constructor
      · intro t
        have y := u i t
        exact ⟨y,(e y).trans (congrArg (fun v : z.Tops => v.val.val) t)⟩
      · rintro ⟨y,t⟩
        exact Subtype.ext (Fin.ext ((e y).symm.trans t))
    have v : (childAt h V k.val).Nonempty := ⟨k.val,m ▸ z.hubs.own k⟩
    have y := (b a).down v g.exists_at
    rw [← m] at y
    apply y.equal
    · intro i t
      have f : R.ofAxis i = a := u i t
      rw [Peel.pile,f,ite_eq_left l];exact Same.congr rfl
    · intro i t
      have f : R.ofAxis i = a := u i t
      have r := close i (by rw [f];exact l)
      simp [underPrice,r]
    intro i t
    have f : R.ofAxis i = a := u i t
    rw [Peel.pile,f,ite_eq_left l]
    rfl
  · have e : {i | z.hubs.ofAxis i = k} = V := by
      ext i
      refine ⟨u i,fun t => ?_⟩
      have w := (Released.kept z (i:=i) (by rwa [show R.ofAxis i = a from t])).1
      have y := (Released.kept z (i:=k.val) l).1
      exact Subtype.ext (w.trans ((congrArg R.hub t).trans (y.symm.trans k.property)))
    have a₀ : z.hubs.hub k = R.hub a :=
      k.property.symm.trans (Released.kept z (i:=k.val) l).1
    rw [e,a₀]
    have c (i) (f : R.ofAxis i = a) := (Released.kept z (i:=i) (by rwa [f])).2.2
    exact (b a).equal (fun i u => Same.full (c _ u)) (fun _ _ => rfl) (fun i u => (c _ u).len)


end NR15.TwinTree
