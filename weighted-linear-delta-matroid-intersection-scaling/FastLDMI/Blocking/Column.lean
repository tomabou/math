import FastLDMI.Blocking.Forest

/-!
Propagation through an active column tree. Two proportional active
columns have the same support. When an independent column pair occurs,
all rows meeting either column are in one connected component of the
next graph. This disjunction composes along any active path.
-/

namespace FastLDMI.Blocking.Forest
open Root

variable {X I K : Type} [Field K] {B : I → X → K} {A : I → Prop}
  {F G : Graph X} {H : Graph I} {x y z : X} {i j : I}

def Dep (A : I → Prop) (B : I → X → K) (x y : X) :=
  ∀ i, A i → ∀ j, A j → minor B i j x y = 0

def Wired (A : I → Prop) (B : I → X → K) (H : Graph I) (x y : X) :=
  ∀ i, A i → (B i x ≠ 0 ∨ B i y ≠ 0) →
    ∀ j, A j → (B j x ≠ 0 ∨ B j y ≠ 0) → Chain A H i j

def plies (B : I → X → K) (F : Graph X) (i j : I) :=
  ∃ x y, F x y ∧ minor B i j x y ≠ 0

theorem plies_rev (h : plies B F i j) : plies B F j i := by
  obtain ⟨x,y,e,d⟩ := h
  exact ⟨x,y,e,cross_swap d⟩

theorem Dep.symm (h : Dep A B x y) : Dep A B y x :=
  fun i hi j hj => by rw [minor_flip,h i hi j hj,neg_zero]

theorem Dep.sub (h : Dep A B x y) (hy : live A B y) (hi : A i)
    (nz : B i x ≠ 0) : B i y ≠ 0 := by
  obtain ⟨j,hj,hk⟩ := hy
  intro e
  exact mul_ne_zero nz hk (by simpa [minor,cross,pairAt,e] using h i hi j hj)

theorem Dep.trans (h : Dep A B x y) (k : Dep A B y z) (hy : live A B y) :
    Dep A B x z := by
  intro i hi j hj
  by_cases a : B i x ≠ 0 ∨ B j x ≠ 0
  · have q : (B i y,B j y) ≠ 0 := by
      intro e
      have iz : B i y = 0 := congrArg Prod.fst e
      have jz : B j y = 0 := congrArg Prod.snd e
      exact a.elim (fun r => h.sub hy hi r iz) (fun r => h.sub hy hj r jz)
    rw [minor_transpose]
    apply cross_trans q
    · exact (minor_transpose B i j x y).symm.trans (h i hi j hj)
    · exact (minor_transpose B i j y z).symm.trans (k i hi j hj)
  push Not at a
  simp [minor,cross,pairAt,a.1,a.2]

theorem Wired.symm (h : Wired A B H x y) : Wired A B H y x :=
  fun _ hi ui _ hj uj => h _ hi ui.symm _ hj uj.symm

theorem Wired.attach (h : Wired A B H x y) (k : Dep A B y z) (hy : live A B y) :
    Wired A B H x z :=
  fun _ hi ui _ hj uj => h _ hi (ui.imp_right (k.symm.sub hy hi))
    _ hj (uj.imp_right (k.symm.sub hy hj))

theorem Wired.join (h : Wired A B H x y) (k : Wired A B H y z) (hy : live A B y) :
    Wired A B H x z := by
  obtain ⟨m,hm,em⟩ := hy
  have path (i) (hi : A i) (e : B i x ≠ 0 ∨ B i z ≠ 0) : Chain A H i m := by
    rcases e with e|e
    · exact h _ hi (.inl e) _ hm (.inr em)
    · exact k _ hi (.inr e) _ hm (.inl em)
  exact fun i hi ui j hj uj => .join (path i hi ui) (.rev (path j hj uj))

theorem joined_edge (e : F x y) (hi : A i) (hj : A j) (d : minor B i j x y ≠ 0) :
    Wired A B (plies B F) x y := by
  have path (m) (hm : A m) (em : B m x ≠ 0 ∨ B m y ≠ 0) : Chain A (plies B F) i m := by
    have nz : pairAt B x y m ≠ 0 := by simp [pairAt,Prod.ext_iff]; exact fun p => em.resolve_left (not_not.mpr p)
    rcases cross_split d nz with im|mj
    · exact .step hi hm ⟨x,y,e,im⟩
    exact .join (.step hi hj ⟨x,y,e,d⟩) (.rev (.step hm hj ⟨x,y,e,mj⟩))
  exact fun m hm em n hn en => .join (.rev (path m hm em)) (path n hn en)

theorem Chain.columns (p : Chain (live A B) F x y) :
    Dep A B x y ∨ Wired A B (plies B F) x y := by
  induction p with
  | here _ => exact .inl fun _ _ _ _ => minor_eq .. 
  | @step x y hx hy e =>
    by_cases d : Dep A B x y
    · exact .inl d
    unfold Dep at d
    push Not at d
    obtain ⟨i,hi,j,hj,hij⟩ := d
    exact .inr (joined_edge e hi hj hij)
  | rev _ ih => exact ih.imp Dep.symm Wired.symm
  | join p _ ih ik =>
    have hy := p.ends.2
    rcases ih with h|h <;> rcases ik with k|k
    · exact .inl (h.trans k hy)
    · exact .inr (k.symm.attach h.symm hy).symm
    · exact .inr (h.attach k hy)
    exact .inr (h.join k hy)

theorem Covers.propagate (h : Covers (live A B) F G) (rev : ∀ ⦃x y⦄, G x y → G y x) :
    Covers A (plies B F) (plies B G) where
  exact _ _ e := by
    obtain ⟨x,y,w,d⟩ := e
    exact ⟨x,y,h.exact w,d⟩
  connected i j e hi hj := by
    obtain ⟨x,y,w,d⟩ := e
    have lx : live A B x := (minor_col d).elim (fun a => ⟨i,hi,a⟩) (fun b => ⟨j,hj,b⟩)
    have ly : live A B y := (minor_col (minor_swap d)).elim
      (fun a => ⟨i,hi,a⟩) (fun b => ⟨j,hj,b⟩)
    have conn := (h.connected w lx ly).columns.resolve_left (fun dep => d (dep i hi j hj))
    rw [minor_transpose] at d
    exact conn _ hi (minor_col d) _ hj (minor_col (minor_swap d))
  dead i j e _ hj := by
    obtain ⟨x,y,w,d⟩ := e
    by_contra! miss
    have sat : Satisfies A B F (B i) := by
      intro p q f r hr
      have z : minor B i r p q = 0 := not_ne_iff.mp fun k => miss r hr ⟨p,q,f,k⟩
      simp only [minor,cross,pairAt,sub_eq_zero] at z
      rw [mul_comm,mul_comm (B r q)]
      exact z.symm
    have z := (h.tests rev _).mp sat w j hj
    exact d (by simp only [minor,cross,pairAt]; linear_combination -z)

end FastLDMI.Blocking.Forest
