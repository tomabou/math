import Rank2.Internal.NajiBack

/-! The extension step for the homogeneous Naji system. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V A : Type} [AddCommGroup A] {E : V → V → Prop}
  {f : V → V → A} {v i j k : V}

structure Extension (E : V → V → Prop) (v : V) (f : V → V → A) : Prop where
  laws : Eqns E f 0
  base : ∀ i j, i ≠ v → j ≠ v → i ≠ j → f i j = 0

theorem Extension.symmetric (r : Extension E v f) (e : E i j) : f i j = f j i :=
  sub_eq_zero.mp (r.laws.edge e)

theorem Extension.clique (r : Extension E v f) (p : Prime E)
    (hi : E v i) (hj : E v j) (h : f v i ≠ f v j) : E i j := by
  by_contra e
  have hn : i ≠ j := fun he => h (he ▸ rfl)
  have niv := (p.ne hi).symm
  have njv := (p.ne hj).symm
  have q := r.laws.angle hn e (p.symm hi) (p.symm hj)
  rw [r.base j i njv niv hn.symm,r.base i j niv njv hn] at q
  exact h (by simpa [sub_eq_zero] using q)

theorem Extension.outside (r : Extension E v f) (p : Prime E) (iv : i ≠ v) (hi : ¬ E v i)
    (hj : E v j) (ij : ¬ E i j) : f i v = 0 :=
  (r.laws.line hj (mt p.symm hi) ij).trans
    (r.base i j iv (p.ne hj).symm (fun e => hi (e.symm ▸ hj)))

theorem Extension.boundary (r : Extension E v f) (p : Prime E) (iv : i ≠ v) (hi : ¬ E v i)
    (hj : E v j) (ij : E i j) : f v i = f v j + f i v := by
  have q := r.laws.angle iv.symm hi hj ij
  rw [r.base j i (p.ne hj).symm iv (p.ne ij).symm,r.symmetric (p.symm hj)] at q
  linear_combination (norm := abel) - q

theorem Extension.multiple (r : Extension E v f) (p : Prime E)
    (hy : E v j) (hz : E v k) (h : f v j ≠ f v k) (iv : i ≠ v) (hi : ¬ E v i) :
    f i v = 0 := by
  by_cases ij : E i j
  · by_cases ik : E i k
    · have a := r.boundary p iv hi hy ij
      have b := r.boundary p iv hi hz ik
      exact (h (add_right_cancel (a.symm.trans b))).elim
    · exact r.outside p iv hi hz ik
  · exact r.outside p iv hi hy ij

theorem Extension.flat (r : Extension E v f) (p : Prime E)
    (hy : E v j) (hz : E v k) : f v j = f v k := by
  by_contra h
  have align (x y : V) (xv : x ≠ v) (yv : y ≠ v) (hx : ¬E v x)
      (xy : E x y) : f v x = f v y := by
    by_cases ey : E v y
    · rw [r.boundary p xv hx ey xy,r.multiple p hy hz h xv hx,add_zero]
    · exact r.laws.line xy hx ey
  have single (x : V) (xv : x ≠ v) : {z | z ≠ v ∧ f v z = f v x}.Subsingleton := by
    let S := {z | z ≠ v ∧ f v z = f v x}
    have rect : Rectangle E S Sᶜ := by
      apply Rectangle.of_factor (E v) (fun i => i = v ∨ E v i)
      intro i hi l hl
      by_cases lv : l = v
      · subst l; simp [p.swap i v]
      have neq : f v i ≠ f v l := fun eq => hl ⟨lv,eq.symm.trans hi.2⟩
      exact ⟨fun e => ⟨Classical.byContradiction fun en => neq (align i l hi.1 lv en e),.inr
        (Classical.byContradiction fun en => neq (align l i lv hi.1 en (p.symm e)).symm)⟩,
        fun e => r.clique p e.1 (e.2.resolve_left lv) neq⟩
    apply (p.simple S rect).resolve_right
    intro u
    have hv : v ∈ Sᶜ := fun hi => hi.1 rfl
    have le (i : V) (e : E v i) : f v i = f v x := by
      by_contra h
      exact p.ne e (u hv (fun hi => h hi.2))
    exact h ((le j hy).trans (le k hz).symm)
  have complete (x : V) (xv : x ≠ v) : E v x := by
    obtain ⟨y,yx,yv,e⟩ := p.other x v xv
    by_contra hx
    exact yx (single x xv ⟨yv,(align x y xv yv hx e).symm⟩ ⟨xv,rfl⟩)
  apply p.twin (p.ne hy)
  intro i iv ij
  have neq : f v j ≠ f v i := fun eq => ij
    (single j (p.ne hy).symm ⟨iv,eq.symm⟩ ⟨(p.ne hy).symm,rfl⟩)
  exact iff_of_true (complete i iv) (r.clique p hy (complete i iv) neq)

theorem Extension.constant (r : Extension E v f) (p : Prime E) (hy : E v j) (iv : i ≠ v) :
    f v i = f v j := by
  let S := {x | x = v ∨ f v x ≠ f v j}
  have iN (x : V) (hx : x ∈ S) (xv : x ≠ v) : ¬E v x :=
    fun ex => (hx.resolve_left xv) (r.flat p ex hy)
  have rect : Rectangle E S Sᶜ := by
    apply Rectangle.of_factor (fun x => x = v ∨ f x v ≠ 0) (E v)
    intro x hx y hy'
    have yv : y ≠ v := fun he => hy' (.inl he)
    have eq : f v y = f v j := Classical.byContradiction fun h => hy' (.inr h)
    by_cases xv : x = v
    · subst x; simp
    have nx := iN x hx xv
    have hx' := hx.resolve_left xv
    constructor
    · intro e
      have ey : E v y := Classical.byContradiction fun ny => hx' ((r.laws.line e nx ny).trans eq)
      have h := r.boundary p xv nx ey e
      exact ⟨.inr (fun hf => hx' (by rw [h,hf,add_zero,eq])),ey⟩
    · intro e
      exact Classical.byContradiction fun n => (e.1.resolve_left xv) (r.outside p xv nx e.2 n)
  have sub : S.Subsingleton := by
    apply (p.simple S rect).resolve_right
    obtain ⟨k,-,kj,hk⟩ := p.other v j (p.ne hy)
    intro t
    exact kj (t (fun h => (h.resolve_left (p.ne hk).symm) (r.flat p hk hy))
      (fun h => (h.resolve_left (p.ne hy).symm) rfl))
  by_contra h
  exact iv (sub (.inr h) (.inl rfl))

theorem Extension.trivial (r : Extension E v f) (p : Prime E) : Trivial E f := by
  obtain ⟨k,hk⟩ := p.has v
  refine ⟨fun i => if i = v then f v k else 0,0,?_,?_⟩
  · intro i j hn e
    by_cases iv : i = v
    · subst i; simpa using r.constant p hk hn.symm
    simp only [iv,ite_false]
    by_cases jv : j = v
    · subst j
      have hi := mt p.symm e
      by_cases ik : E i k
      · have q := r.boundary p iv hi hk ik
        rw [r.constant p hk iv] at q
        simpa using q.symm
      · exact r.outside p iv hi hk ik
    exact r.base i j iv jv hn
  · intro i j e
    by_cases iv : i = v
    · subst i; simp [(p.ne e).symm,r.flat p e hk]
    by_cases jv : j = v
    · subst j; simp [iv,r.symmetric e,r.flat p (p.symm e) hk]
    simp [iv,jv,r.base i j iv jv (p.ne e)]

theorem Rigid.add (p : Prime E) (q : Rigid (drop E v) A) : Rigid E A := by
  intro f h
  obtain ⟨w,c,hn,he⟩ := q _ (h.restrict v)
  let u := fun i => if iv : i ≠ v then w ⟨i,iv⟩ else 0
  apply Trivial.restore u c
  apply Extension.trivial (v := v) _ p
  refine ⟨h.offset p u c,?_⟩
  intro i j iv jv ij
  rw [sub_eq_zero]
  simp only [basic,u]
  split
  · exact he ⟨i,iv⟩ ⟨j,jv⟩ (by assumption)
  · exact hn ⟨i,iv⟩ ⟨j,jv⟩ (fun e => ij (congrArg Subtype.val e)) (by assumption)

end Rank2.Internal.Naji
