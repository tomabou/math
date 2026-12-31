import NR53.Shape
import NR53.Dummy
import NR53.Guide

/-! P.15, switch of the pivot side. Two elementary necessary conditions for a successful alternating test. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I J H U : Type} [Field F] [Fintype I] {A : Matrix I I F}
  {c z : I → F} {i j : I}

section

theorem Test.not_scalar (h : Test A c z 0) (u : F) : c ≠ u • z := by
  intro e
  have g := h (cons (-u) (cons 1 (0 : I → F))) (by
    rw [action,action,dot_cons,e]
    simp [cons_eq_zero]
    ext (_|j) <;> simp)
  simp [cons_eq_zero] at g

theorem Test.awake [DecidableEq I] (h : Test A c z 0) (l : c i = 0) (r : z i = 0) :
    ∃ j, A j i ≠ 0 := by
  by_contra! m
  have u : A *ᵥ axis F i = 0 := by ext j; exact (dot_axis _ _).trans (m j)
  have g := h (cons 0 (cons 0 (axis F i))) (by
    rw [action,action,dot_cons,dot_axis,dot_axis,l,r,u]
    simp [cons_zero])
  have p := congrFun (cons_eq_zero.mp (cons_eq_zero.mp g).2).2 i
  simp [axis] at p

namespace Hubs
variable [DecidableEq I] {D : Family F I U} {R : Hubs D H} {T : Finset U}

theorem success.hit (h : (R.inputRow c).success (axis F i) T) :
    ∃ y, R.port T y = i := by
  by_contra! e
  have p : Test (D.B.submatrix (R.port T) (R.port T)) (c ∘ R.port T)
      (axis F i ∘ R.port T) 0 := h
  exact p.nonzero_right (funext (fun x => by simp [axis,e x]))

theorem reachable (x : I → F) (w : x ∈ R.W T c) (v : x i ≠ 0) :
    ∃ S ⊆ T, (R.inputRow c).success (axis F i) S := by
  by_contra! g
  exact v ((axis_dot _ i).symm.trans (w _ g))

end Hubs

end

/-! If a non-pivot direction is reached and the pivot cannot be read by the input, both a contact and an input must occur outside this part. -/
namespace Hubs
variable [DecidableEq I] {D : Family F I U} {R : Hubs D H} {T S : Finset U}
  {a k : H}

def on (R : Hubs D H) (S : Finset U) (x : I) := ∃ y : Ports S, R.port S y = x

theorem success.own (h : (R.inputRow c).success (axis F i) T)
    (r : R.ofAxis i = k) (v : i ≠ R.hub k) :
    R.on T (R.hub k) ∧ ∀ j, R.on T j → R.ofAxis j = k → j=i ∨ j=R.hub k := by
  obtain ⟨⟨u,(_|_)⟩,e⟩ := h.hit
  · have eq : R.tag u = k := (R.port_tag T (u,false)).symm.trans ((congrArg _ e).trans r)
    refine ⟨⟨(u,true),congrArg R.hub eq⟩,?_⟩
    rintro _ ⟨⟨w,z⟩,rfl⟩ g
    have e' : Function.Injective (R.port T) := h.inj
    have l : w = u := distinct_tag e' (((R.port_tag T (w,z)).symm.trans g).trans eq.symm)
    subst w
    cases z
    · exact .inl e
    · exact .inr (congrArg R.hub eq)
  · have eq : R.tag u = k := (R.port_tag T (u,true)).symm.trans ((congrArg _ e).trans r)
    exact (v (e.symm.trans (congrArg R.hub eq))).elim

theorem success.both (h : (R.inputRow c).success (axis F i) T)
    (r : R.ofAxis i = k) (v : i ≠ R.hub k)
    (g : R.NoInside D.B) (u : c (R.hub k) = 0) :
    (∃ x, R.on T x ∧ R.ofAxis x ≠ k ∧ D.B x (R.hub k) ≠ 0) ∧
    (∃ y, R.on T y ∧ R.ofAxis y ≠ k ∧ c y ≠ 0) := by
  classical
  obtain ⟨⟨w,e⟩,l⟩ := h.own r v
  have z : Test (D.B.submatrix (R.port T) (R.port T)) (c ∘ R.port T)
      (axis F i ∘ R.port T) 0 := h
  constructor
  · obtain ⟨j,t⟩ := z.awake (i:=w) (by simp [e,u]) (by simp [e,axis,Ne.symm v])
    have f : D.B (R.port T j) (R.hub k) ≠ 0 := by simpa [e] using t
    exact ⟨_,⟨j,rfl⟩,fun p => f (g _ _ (p.trans (R.own k).symm)),f⟩
  · by_contra! b
    apply z.not_scalar (c i)
    ext j
    change c (R.port T j) = c i * axis F i (R.port T j)
    by_cases p : R.ofAxis (R.port T j) = k
    · rcases l _ ⟨j,rfl⟩ p with e|e
      · simp [e,axis]
      · simp [e,axis,u,Ne.symm v]
    · have n : R.port T j ≠ i := by rintro q; exact p ((congrArg _ q).trans r)
      simp [axis,n,b _ ⟨j,rfl⟩ p]

/-! The P.15 side change uses one nonzero non-pivot projection in the child. It needs two distinct non-pivot directions there, without a surjectivity assumption on that projection. -/
section
variable {L : H → Prop} {row : I → Prop} {h : H}

structure Plane (R : Hubs D H) (S : Finset U) (L : H → Prop) (c : I → F) : Prop where
  internal : ∀ i ∈ S, L (R.tag i)
  reaches : ∀ x, (∀ i, ¬L (R.ofAxis i) → x i = 0) → c ⬝ᵥ x = 0 → x ∈ R.W S c

structure Broad (R : Hubs D H) (k : H) : Prop where
  two : ∃ i j, R.ofAxis i = k ∧ R.ofAxis j = k ∧ i ≠ R.hub k ∧ j ≠ R.hub k ∧ i ≠ j

theorem Plane.inside (v : Plane R S L c) (m : T ⊆ S) (b : R.on T i) :
    L (R.ofAxis i) := by
  obtain ⟨j,rfl⟩ := b
  rw [port_tag]
  exact v.internal _ (m j.1.2)

theorem Plane.tip (v : Plane R S L c) (r : L k) (f : R.Broad k) :
    ∃ i, R.ofAxis i = k ∧ i ≠ R.hub k ∧
      ∃ T ⊆ S, (R.inputRow c).success (axis F i) T := by
  obtain ⟨i,j,x,y,u,w,z⟩ := f.two
  by_cases e : c i = 0
  · refine ⟨i,x,u,reachable (axis F i) (v.reaches _ ?_ (by simp [e])) (by simp [axis])⟩
    intro p l
    have b : p ≠ i := by rintro rfl; exact l (x.symm ▸ r)
    simp [axis,b]
  · let a := c j • axis F i - c i • axis F j
    refine ⟨j,y,w,reachable a (v.reaches _ ?_ ?_) ?_⟩
    · intro p l
      have b : p ≠ i := by rintro rfl; exact l (x.symm ▸ r)
      have g : p ≠ j := by rintro rfl; exact l (y.symm ▸ r)
      simp [a,axis,b,g]
    · simp [a,dotProduct_sub,dotProduct_smul,mul_comm]
    · simp [a,axis,Ne.symm z,e]

theorem Plane.turn (v : Plane R S L c) (r : L k) (f : R.Broad k)
    (g : R.NoInside D.B) (u : c (R.hub k) = 0)
    (outside : ∀ i, L (R.ofAxis i) → R.ofAxis i ≠ k → ¬row i)
    (opposite : ∀ i j, D.B i j ≠ 0 → ¬row i → row j) :
    row (R.hub k) ∧ ∃ y, L (R.ofAxis y) ∧ ¬row y ∧ c y ≠ 0 := by
  obtain ⟨i,a,b,T,m,s⟩ := v.tip r f
  obtain ⟨⟨x,e,t,l⟩,⟨y,d,n,z⟩⟩ := s.both a b g u
  exact ⟨opposite _ _ l (outside x (v.inside m e) t),
    y,v.inside m d,outside y (v.inside m d) n,z⟩

end

end Hubs

/-! Two test rows cannot reach an axis of a second part in a contact-free packet unless another contact is available. -/
section

theorem Test.only [DecidableEq I] (h : Test A c z 0) (a : A = 0)
    (p : z i = 0) (q : z j = 0) : i = j := by
  have u : c i ≠ 0 := by
    intro g
    obtain ⟨b,e⟩ := h.awake g p
    exact e (by rw [a]; rfl)
  let x := c j • axis F i - c i • axis F j
  have l : c ⬝ᵥ x = 0 ∧ z ⬝ᵥ x = 0 := by
    simp [x,dotProduct_sub,dotProduct_smul,p,q,mul_comm]
  have g := h (cons 0 (cons 0 x)) (by
    rw [action,action,dot_cons,l.1,l.2,a]
    simp [cons_zero])
  have t := congrFun (cons_eq_zero.mp (cons_eq_zero.mp g).2).2 j
  by_contra w
  simp [x,axis,Ne.symm w,u] at t

namespace Hubs
variable [DecidableEq I] {D : Family F I U} {R : Hubs D H} {T S : Finset U}
  {a k : H} {L : H → Prop}

def ContactFree (D : Family F I U) (R : Hubs D H) (L : H → Prop) :=
  ∀ i j, L (R.ofAxis i) → L (R.ofAxis j) → D.B i j = 0

theorem Plane.blank (v : Plane R S L c) (m : T ⊆ S) (g : ContactFree D R L) :
    D.B.submatrix (R.port T) (R.port T) = 0 := by
  ext i j
  exact g _ _ (v.inside m ⟨i,rfl⟩) (v.inside m ⟨j,rfl⟩)

theorem Plane.same_part (v : Plane R S L c) (g : ContactFree D R L)
    (m : T ⊆ S) (a : (R.inputRow c).success z T) (x : ↥T) :
    ∃ i, R.ofAxis i = R.tag x ∧ z i ≠ 0 := by
  classical
  by_contra! q
  have b : Test (D.B.submatrix (R.port T) (R.port T)) (c ∘ R.port T)
      (z ∘ R.port T) 0 := a
  have u := b.only (v.blank m g) (i:=(x,false)) (j:=(x,true))
    (q _ (port_tag R T (x,false))) (q _ (port_tag R T (x,true)))
  cases u

end Hubs

end

/-! No nontrivial grouping is contact-free. Thus each nonsingleton grouping in a bipartite table contains a marked (row) part. -/
namespace Hubs
variable [DecidableEq I] {D : Family F I U} {R : Hubs D H} {T S : Finset U}
  {a k : H}
variable {L : H → Prop} {row : I → Prop} {h : H}

theorem Plane.blocks_local (v : Plane R S L c) (g : ContactFree D R L) (k : H) (z : I → F)
    (eq : ∀ i, R.ofAxis i = k → z i = c i)
    (out : ∀ i, R.ofAxis i ≠ k → z i = 0) : R.Blocks S c z := by
  intro T m r
  have h : Test (D.B.submatrix (R.port T) (R.port T)) (c ∘ R.port T)
      (z ∘ R.port T) 0 := r
  apply h.different
  ext i
  obtain ⟨x,w,n⟩ := v.same_part g m r i.1
  have p : R.ofAxis x = k := by_contra (fun l => n (out _ l))
  exact (eq _ ((port_tag R T i).trans (w.symm.trans p))).symm

theorem Plane.every (v : Plane R S L c) (g : ContactFree D R L) (l : L k) :
    ∃ i, R.ofAxis i = k ∧ c i ≠ 0 := by
  by_contra! n
  let u := R.hub k
  have e : R.ofAxis u = k := R.own k
  have w : axis F u ∈ R.W S c := by
    refine v.reaches _ ?_ (by simp [n u e])
    intro i a
    have s : i ≠ u := by rintro rfl; exact a (e.symm ▸ l)
    simp [axis,s]
  obtain ⟨T,m,r⟩ := reachable _ w (i:=u) (by simp [axis])
  have h : Test (D.B.submatrix (R.port T) (R.port T)) (c ∘ R.port T)
      (axis F u ∘ R.port T) 0 := r
  apply h.not_scalar 0
  ext i
  obtain ⟨x,b,t⟩ := v.same_part g m r i.1
  by_cases s : x = u
  · have a := ((port_tag R T i).trans b.symm).trans ((congrArg R.ofAxis s).trans e)
    simp [n _ a]
  · simp [axis,s] at t

theorem Plane.unique (v : Plane R S L c) (g : ContactFree D R L) (u : L k) (w : L h) : k = h := by
  classical
  by_contra a
  obtain ⟨i,e,p⟩ := v.every g u
  obtain ⟨j,f,q⟩ := v.every g w
  let x := c j • axis F i - c i • axis F j
  let z := fun l => if R.ofAxis l = k then c l else 0
  have l : x ∈ R.W S c := by
    refine v.reaches _ ?_ (by simp [x,dotProduct_sub,dotProduct_smul,mul_comm])
    intro y t
    have b : y ≠ i := by rintro rfl; exact t (e.symm ▸ u)
    have d : y ≠ j := by rintro rfl; exact t (f.symm ▸ w)
    simp [x,axis,b,d]
  have r := l z (v.blocks_local g k z (fun i p => ite_eq_left p) (fun i p => ite_eq_right p))
  simp [z,x,dotProduct_sub,dotProduct_smul,e,f,Ne.symm a,p,q] at r

theorem Plane.marked (v : Plane R S L c) (u : L k) (w : L h) (f : k ≠ h)
    (opposite : ∀ i j, D.B i j ≠ 0 → ¬row i → row j) :
    ∃ i, L (R.ofAxis i) ∧ row i := by
  by_contra! b
  apply f
  exact v.unique (fun i j x y => by_contra (fun l => b _ y (opposite _ _ l (b _ x)))) u w

/-! P.15 for a full class of the shared-pivot decomposition. False denotes the column side. A lost child pivot forces a change from a row to a column. -/
section
open Classical
variable [Fintype U] {E : R.Resolution} {g : Guide E} {γ : I → Bool} {q : Bool}

theorem Resolution.plane (E : R.Resolution) (u : E.full k) :
    R.Plane (univ.filter (fun i => E.together k (R.tag i))) (E.together k) (E.row k) :=
  ⟨fun _ i => (mem_filter.mp i).2, fun x a b => (E.inside u x).mpr ⟨a,b⟩⟩

theorem Resolution.has_row (u : E.full k) (a : Graded D.B γ Bool.not)
    (v : E.together k h) (d : k ≠ h) :
    ∃ i, E.together k (R.ofAxis i) ∧ γ i = true := by
  apply (E.plane u).marked (E.eqv.refl k) v d
  intro i j p w
  simp [a i j p,Bool.eq_false_iff.mpr w]

theorem Guide.turn (g : Guide E) (a : Graded D.B γ Bool.not)
    (c : ∀ i, D.c i ≠ 0 → γ i = q)
    (u : E.full k) (f : R.Broad k) (v : R.NoInside D.B)
    (outside : ∀ i, E.together k (R.ofAxis i) → R.ofAxis i ≠ k → γ i = false)
    (z : E.row k (R.hub k) = 0) :
    γ (R.hub k) = true ∧ γ (g.pin k) = false := by
  have t : ∀ i, E.together k (R.ofAxis i) → R.ofAxis i ≠ k → ¬γ i = true :=
    fun i e n => by simp [outside i e n]
  obtain ⟨r,j,_,p,s⟩ := (E.plane u).turn (E.eqv.refl k) f v z t
    (fun i j l w => by simp [a _ _ l,w])
  have e := E.one_grade a (by intro b; simp) c u (g.atPin u) s
  exact ⟨r,by simp [e,p]⟩

theorem Guide.reuse (g : Guide E) (a : Graded D.B γ Bool.not)
    (c : ∀ i, D.c i ≠ 0 → γ i = q)
    (u : E.full k) (f : R.Broad k) (v : R.NoInside D.B)
    (outside : ∀ i, E.together k (R.ofAxis i) → R.ofAxis i ≠ k → γ i = false)
    (prefer : E.row k (R.hub k) ≠ 0 → g.pin k = R.hub k) :
    g.pin k = R.hub k ∨ (γ (R.hub k) = true ∧ γ (g.pin k) = false) := by
  by_cases e : E.row k (R.hub k) = 0
  · exact .inr (g.turn a c u f v outside e)
  · exact .inl (prefer e)

end

end Hubs

end NR53.Skew
