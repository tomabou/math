import NR53.SafeDirs

/-! The falling axes in each live block form a basis for its old
response space. The dual formulation avoids choosing a basis of the
whole ambient module. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
namespace Guide
variable (g : Guide E) {x z : I → F} {P : I → Prop} {b : I}

theorem pin_eq (h : E.full k) : g.point (g.pin k) = g.pin k :=
  g.group.mpr (E.eqv.symm (E.atom (g.atPin h)))

theorem vector_pin (h : E.full k) : g.vec (g.pin k) = axis F (g.pin k) := by
  have c : g.coeff (g.pin k) = 0 :=
    ite_eq_right (fun m => m.2 (g.pin_eq h).symm)
  rw [vec,c,zero_smul,sub_zero]

theorem off_vec (i : I) (h : ∀ j, g.point j = g.point i → z ⬝ᵥ g.vec j = 0) : z i = 0 := by
  have q := h i rfl
  by_cases d : E.full (R.ofAxis i)
  · have v := h (g.point i) (g.pin_eq d)
    change z ⬝ᵥ g.vec (g.pin (R.ofAxis i)) = 0 at v
    rw [g.vector_pin d,dot_axis] at v
    rw [vec,dotProduct_sub,dot_axis,dotProduct_smul,dot_axis,point,v,smul_zero,sub_zero] at q
    exact q
  · rwa [g.trivial_vec d,dot_axis] at q

theorem active_span (v : R.On g.pin b x) (a : x ∈ R.W univ D.c)
    (u : ∀ i, g.point i = b → g.active i → z ⬝ᵥ g.vec i = 0) : z ⬝ᵥ x = 0 := by
  by_cases d : ∃ k, g.pin k = b ∧ E.full k
  · obtain ⟨k,e,f⟩ := d
    let c := z (g.pin k) / E.row k (g.pin k)
    have h : z ⬝ᵥ x = c • (E.row k ⬝ᵥ x) := by
      rw [← smul_dotProduct]
      apply sum_congr rfl
      intro i _
      by_cases m : g.point i = b
      · have r := g.group.mp (e.trans m.symm)
        have t := (E.same r).mp f
        apply congrArg (· * x i)
        by_cases q : i = g.point i
        · have y : i = g.pin k := q.trans (m.trans e.symm)
          rw [y,Pi.smul_apply,smul_eq_mul]
          exact (div_mul_cancel₀ _ (g.atPin f)).symm
        have y := u i m (by rwa [active,ite_eq_left t])
        rw [vec,dotProduct_sub,dot_axis,dotProduct_smul,dot_axis,coeff,
          ite_eq_left (And.intro t q),← E.agree r,m,← e,smul_eq_mul,sub_eq_zero] at y
        rw [y,Pi.smul_apply,smul_eq_mul]
        unfold c
        ring
      · rw [v i m,mul_zero,mul_zero]
    rw [h,((E.span x).mp a).1 _ f,smul_zero]
  · apply sum_eq_zero
    intro i _
    by_cases m : g.point i = b
    · have n : ¬E.full (R.ofAxis i) := fun y => d ⟨_,m,y⟩
      by_cases h : i ≠ R.hub (R.ofAxis i) ∨ E.dark (R.ofAxis i)
      · rw [((E.span x).mp a).2 _ n h,mul_zero]
      · have q := u i m (by rw [active,ite_eq_right n]; tauto)
        rw [g.trivial_vec n,dot_axis] at q
        rw [q,zero_mul]
    · rw [v i m,mul_zero]

/-! Closing the active groups under source and active-to-passive
contacts. The odd-minor upper bound forces every active group into
this closure. -/
def space (g : Guide E) (P : I → Prop) (b : I) (x : I → F) :=
  R.On g.pin b x ∧ (P b → x ∈ R.W univ D.c)

theorem localPart (v : R.On g.pin (g.pin k) x) : E.onPart k x :=
  fun i n => v i (fun q => n (g.group.mp q.symm))

theorem small_cut (u : ∀ k, P (g.pin k) → ¬E.dark k) (h : P b) :
    R.Thin g.pin b (g.space P b) := by
  by_cases d : ∃ k, g.pin k = b
  · obtain ⟨k,rfl⟩ := d
    by_cases m : E.full k
    · exact Or.inl ⟨E.row k,fun _ v w => ⟨v,fun _ =>
        E.in_space m (g.localPart v) w⟩⟩
    · refine Or.inr ⟨k,fun _ w => (E.singleton (g.group.mp w.symm) m).symm,
        fun t => ⟨?_,fun _ => Submodule.smul_mem _ t (E.pivot_member m (u _ h))⟩⟩
      intro i q
      have e : i ≠ R.hub k := by rintro rfl; rw [R.own] at q; exact q rfl
      simp [axis,e]
  · refine Or.inl ⟨0,fun y m _ => ⟨m,fun _ => ?_⟩⟩
    have v : y = 0 := funext fun i => m i (fun q => d ⟨_,q⟩)
    rw [v]; exact Submodule.zero_mem _

theorem disjoint (v : R.On g.pin b x) (a : x ∈ R.W univ D.c)
    (m : R.On g.pin i z) (w : z ∈ R.W univ D.c) (q : b ≠ i) :
    x ⬝ᵥ D.B *ᵥ z = 0 := by
  by_contra e
  obtain ⟨r,p⟩ := dot_separates (show x ≠ 0 by rintro rfl; simp at e)
  obtain ⟨s,t⟩ := dot_separates (show z ≠ 0 by rintro rfl; simp at e)
  have u : g.pin (R.ofAxis r) = b := by by_contra n; exact p (v _ n)
  have y : g.pin (R.ofAxis s) = i := by by_contra n; exact t (m _ n)
  subst b i
  exact q (g.group.mpr (E.collision (g.localPart v) a (g.localPart m) w e).2)

structure Closed (g : Guide E) (P : I → Prop) : Prop where
  valid : ∀ k, P (g.pin k) → ¬E.dark k
  start : ∀ i, D.c ⬝ᵥ g.vec i ≠ 0 → P (g.point i)
  carry : ∀ i, g.active i → P (g.point i) → ∀ j, g.point i ≠ g.point j →
    g.vec j ⬝ᵥ D.B *ᵥ g.vec i ≠ 0 → P (g.point j)

/-! No distance calculation is required to prove accessibility.
Any set closed under the indicated transmissions contains all live
directions. -/
namespace Closed
variable {g} (d : g.Closed P)

include d

theorem source (m : g.space P b x) : D.c ⬝ᵥ x = 0 := by
  by_cases h : P b
  · exact E.source _ (m.2 h)
  · apply sum_eq_zero
    intro i _
    by_cases a : g.point i = b
    · have v : D.c i = 0 := g.off_vec i (by
        intro j s
        by_contra u
        exact h ((s.trans a) ▸ d.start _ u))
      rw [v,zero_mul]
    · rw [m.1 _ a,mul_zero]

theorem cross (p : P b) (q : b ≠ j) (v : g.space P b x) (w : g.space P j z) :
    x ⬝ᵥ D.B *ᵥ z = 0 := by
  by_cases h : P j
  · exact g.disjoint v.1 (v.2 p) w.1 (w.2 h) q
  rw [dotProduct_comm]
  apply g.active_span v.1 (v.2 p)
  intro i a u
  rw [dotProduct_comm,D.form.skew,neg_eq_zero]
  apply sum_eq_zero
  intro l _
  by_cases r : g.point l = j
  · have m : (D.B *ᵥ g.vec i) l = 0 := g.off_vec l (by
      intro k e
      rw [dotProduct_comm]
      by_contra n
      exact h ((e.trans r) ▸ d.carry i u (a.symm ▸ p) k
        (by rw [a,e,r]; exact q) n))
    rw [m,mul_zero]
  · rw [w.1 l r,zero_mul]

def certificate (d : g.Closed P) : R.Envelope I :=
  R.envelope g.pin P (g.space P)
    (fun _ _ v => d.source v) (fun _ p _ q _ v _ w => d.cross p q v w)
    (fun _ h => g.small_cut d.valid h) (fun _ h _ v => ⟨v,fun e => False.elim (h e)⟩)

theorem reaches (h : g.active i) : P (g.point i) := by
  by_contra e
  have v : axis F i ⬝ᵥ g.vec i = 0 := by
    apply d.certificate.test (g.member h)
    intro k b y m
    rw [axis_dot]
    exact m.1 i (fun p => e (by rw [point,p]; exact b))
  rw [axis_dot,g.lead] at v
  exact one_ne_zero v

end Closed

end Guide
end

/-! Ideal contact system, keeping only old contacts from a falling
direction (or the source) to a rising direction. Every relevant
part has a unique pivot on one of the two sides. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {A : I → Prop} {x y : I → F}

section

def lit (R : Hubs D H) (A : I → Prop) (k : H) :=
  ∃ i, R.ofAxis i = k ∧ A i

def opposite (R : Hubs D H) (A : I → Prop) (i : I) :=
  ¬ A i ∧ R.lit A (R.ofAxis i)

structure Polar (R : Hubs D H) (A : I → Prop) : Prop where
  source : ∀ i, D.c i ≠ 0 → R.opposite A i
  hit : ∀ i, A i → ∀ j, D.B i j ≠ 0 → R.opposite A j
  star : ∀ k, R.lit A k →
    (∀ i, R.ofAxis i = k → (A i ↔ i ≠ R.hub k)) ∨
    (∀ i, R.ofAxis i = k → (A i ↔ i = R.hub k))

def region (R : Hubs D H) (A : I → Prop) (k : H) (x : I → F) :=
  R.On id k x ∧ (R.lit A k → ∀ i, ¬A i → x i = 0)

namespace Polar
variable (a : R.Polar A)
include a
omit [Fintype U] in
theorem thin (v : R.lit A k) : R.Thin id k (R.region A k) := by
  rcases a.star k v with m|m
  · refine Or.inl ⟨axis F (R.hub k),fun x q z => ⟨q,fun _ i n => ?_⟩⟩
    rw [axis_dot] at z
    by_cases e : R.ofAxis i = k
    · rwa [not_ne_iff.mp (mt (m _ e).mpr n)]
    · exact q i e
  · refine Or.inr ⟨k,fun _ h => h,fun t => ⟨?_,?_⟩⟩
    · intro i e
      have u : i ≠ R.hub k := by rintro rfl; exact e (R.own _)
      simp [axis,u]
    · intro _ i e
      have u : i ≠ R.hub k := by rintro rfl; exact e ((m _ (R.own _)).mpr rfl)
      simp [axis,u]

omit a [Fintype U] in
theorem vanish (v : R.region A k x) (e : R.opposite A i) : x i = 0 := by
  by_cases d : R.ofAxis i = k
  · exact v.2 (by rw [← d]; exact e.2) i e.1
  · exact v.1 _ d

omit [Fintype U] in
theorem base (v : R.region A k x) : D.c ⬝ᵥ x = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases p : D.c i = 0
  · rw [p,zero_mul]
  · rw [vanish v (a.source i p),mul_zero]

omit [Fintype U] in
theorem apart (p : R.lit A k) (v : R.region A k x) (w : R.region A l y) :
    x ⬝ᵥ D.B *ᵥ y = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases d : A i
  · have r : (D.B *ᵥ y) i = 0 := by
      apply sum_eq_zero
      intro j _
      change D.B i j * y j = 0
      by_cases q : D.B i j = 0
      · rw [q,zero_mul]
      · rw [vanish w (a.hit i d j q),mul_zero]
    rw [r,mul_zero]
  · rw [v.2 p _ d,zero_mul]

def bound (a : R.Polar A) : R.Envelope H :=
  R.envelope id (R.lit A) (R.region A)
    (fun _ _ => a.base) (fun _ p _ _ _ v _ w => a.apart p v w)
    (fun _ => a.thin) (fun _ d _ v => ⟨v,fun h => False.elim (d h)⟩)

theorem support [Fintype H] (h : x ∈ R.W univ D.c) (e : ¬A i) : x i = 0 := by
  rw [← axis_dot x i]
  apply a.bound.test h
  intro k v y w
  rw [axis_dot]
  exact w.2 v i e

end Polar

end

/-! In the ideal system a signal reaching any opposite coordinate
makes every falling coordinate of that part individually realizable. -/
namespace Polar
variable [Fintype H] (a : R.Polar A)

include a

theorem full_axis (E : R.Resolution) (e : ¬A j) (w : E.full (R.ofAxis j))
    (d : A i) (u : R.ofAxis i = R.ofAxis j) :
    axis F i ∈ R.W univ D.c := by
  have n : j ≠ i := by rintro rfl; exact e d
  have v : E.together (R.ofAxis j) (R.ofAxis i) := by rw [u]; exact E.eqv.refl _
  have c := E.in_space w (E.diff_on (E.eqv.refl _) v) (E.diff_orth _ j i)
  have b := a.support c e
  simp [Resolution.diff,axis,n] at b
  apply E.in_space w
  · intro l q
    exact Pi.single_eq_of_ne (fun p : l = i => q (by rw [p]; exact v)) _
  · rwa [dot_axis]

theorem transmit (q : R.opposite A j)
    (s : D.c j ≠ 0 ∨ ∃ x ∈ R.W univ D.c, (D.B *ᵥ x) j ≠ 0)
    (d : A i) (u : R.ofAxis i = R.ofAxis j) :
    axis F i ∈ R.W univ D.c := by
  obtain ⟨E⟩ := R.shared_pivot
  by_cases w : E.full (R.ofAxis j)
  · exact a.full_axis E q.1 w d u
  have b : ¬ E.dark (R.ofAxis j) := by
    intro e
    rcases s with v|⟨x,v,r⟩
    · exact v (E.initial _ e)
    · exact r (E.silent _ e _ v)
  have p : j ≠ R.hub (R.ofAxis j) := by
    intro t
    rcases s with v|⟨x,v,r⟩
    · exact v ((congrArg D.c t).trans (E.pivot_input w))
    · exact r ((congrArg (D.B *ᵥ x) t).trans (E.pivot w _ v))
  rcases a.star _ q.2 with f|f
  · exact (q.1 ((f _ rfl).mpr p)).elim
  · rw [(f _ u).mp d]
    exact E.pivot_member w b

theorem seed (q : D.c j ≠ 0) (d : A i) (u : R.ofAxis i = R.ofAxis j) :
    axis F i ∈ R.W univ D.c :=
  a.transmit (a.source _ q) (Or.inl q) d u

theorem spread {l : I} (m : A l) (v : axis F l ∈ R.W univ D.c)
    (q : D.B j l ≠ 0) (d : A i) (u : R.ofAxis i = R.ofAxis j) :
    axis F i ∈ R.W univ D.c := by
  have t : D.B l j ≠ 0 := by rw [D.form.entry]; exact neg_ne_zero.mpr q
  apply a.transmit (a.hit _ m _ t) (Or.inr ⟨_,v,?_⟩) d u
  change D.B j ⬝ᵥ axis F l ≠ 0
  rwa [dot_axis]

end Polar

end

/-! Transfer every old active coordinate to an ideal system on
the same axes. A closure argument replaces construction of triangular
witnesses, and does not demand any path enumeration at run time. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}

section

structure Tracks (g : Guide E) (S : Hubs C G) : Prop where
  polar : S.Polar g.active
  group : ∀ i j, S.ofAxis i = S.ofAxis j ↔ g.point i = g.point j
  base : ∀ j, D.c ⬝ᵥ g.vec j ≠ 0 → C.c j ≠ 0
  carry : ∀ i, g.active i → ∀ j, g.point i ≠ g.point j →
    g.vec j ⬝ᵥ D.B *ᵥ g.vec i ≠ 0 → C.B j i ≠ 0

def proved (g : Guide E) (S : Hubs C G) (b : I) :=
  (∃ i, g.point i = b ∧ g.active i) ∧
  ∀ i, g.point i = b → g.active i → axis F i ∈ S.W univ C.c

namespace Tracks
variable (a : Tracks g S)
include a

omit [Fintype V] in
theorem seen (h : S.lit g.active (S.ofAxis j)) :
    ∃ i, g.point i = g.point j ∧ g.active i := by
  obtain ⟨i,p,q⟩ := h
  exact ⟨_,(a.group _ _).mp p,q⟩

variable [Fintype G]

theorem stable : g.Closed (proved g S) := by
  constructor
  · rintro k ⟨⟨i,m,v⟩,_⟩ d
    have p := g.group.mp m
    have t : ¬ E.full (R.ofAxis i) := fun h => E.inactive d ((E.same p).mp h)
    exact g.still (by rw [E.singleton p t]; exact d) v
  · intro i h
    have e := a.base i h
    exact ⟨a.seen (a.polar.source i e).2,
      fun j v u => a.polar.seed e u ((a.group _ _).mpr v)⟩
  · intro i u p j m v
    have e := a.carry i u j m v
    have r : C.B i j ≠ 0 := by rw [C.form.entry]; exact neg_ne_zero.mpr e
    exact ⟨a.seen (a.polar.hit i u j r).2,
      fun l q d => a.polar.spread u (p.2 _ rfl u) e d ((a.group _ _).mpr q)⟩

theorem all (h : g.active i) : axis F i ∈ S.W univ C.c :=
  (a.stable.reaches h).2 _ rfl h

end Tracks

end

/-! The virtual stars immediately before releasing zero-length
branches. A full group has one rising pivot, a shortening group
has one falling pivot. -/
section

structure Oriented (g : Guide E) (S : Hubs C G) : Prop where
  group : ∀ i j, S.ofAxis i = S.ofAxis j ↔ g.point i = g.point j
  pin : ∀ i, E.full (R.ofAxis i) → S.hub (S.ofAxis i) = g.point i
  old : ∀ i, ¬ E.full (R.ofAxis i) → S.hub (S.ofAxis i) = R.hub (R.ofAxis i)

namespace Oriented
variable (a : Oriented g S) {b : G}
include a
omit [Fintype V] in
theorem same (v : S.ofAxis i = S.ofAxis j) :
    E.together (R.ofAxis i) (R.ofAxis j) := g.group.mp ((a.group _ _).mp v)

omit [Fintype V] in
theorem awake (v : S.ofAxis i = S.ofAxis j) (u : ¬ E.dark (R.ofAxis j)) :
    ¬ E.dark (R.ofAxis i) := by
  intro d
  exact u (by rw [← E.singleton (a.same v) (E.inactive d)]; exact d)

omit [Fintype V] in
theorem polarity (p : S.ofAxis i = b) (u : ¬ E.dark (R.ofAxis i)) :
    (∀ j, S.ofAxis j = b → (g.active j ↔ j ≠ S.hub b)) ∨
    (∀ j, S.ofAxis j = b → (g.active j ↔ j = S.hub b)) := by
  by_cases e : E.full (R.ofAxis i)
  · left
    intro j m
    have d := (E.same (a.same (m.trans p.symm))).mpr e
    rw [Guide.active,ite_eq_left d,← m,a.pin j d]
  · right
    intro j m
    have d := mt (E.same (a.same (m.trans p.symm))).mp e
    rw [Guide.active,ite_eq_right d,and_iff_right (a.awake (m.trans p.symm) u),← m,a.old j d]

omit [Fintype V] in
theorem star (h : S.lit g.active b) :
    (∀ j, S.ofAxis j = b → (g.active j ↔ j ≠ S.hub b)) ∨
    (∀ j, S.ofAxis j = b → (g.active j ↔ j = S.hub b)) := by
  obtain ⟨i,p,u⟩ := h
  exact a.polarity p (fun n => g.still n u)

omit [Fintype V] in
theorem rises (v : g.velocity i = 1) : S.opposite g.active i := by
  have t : ¬ g.active i := fun e => by have := (g.falls i).mpr e; omega
  have r : ¬ E.dark (R.ofAxis i) := fun e => by have := (g.waits i).mpr e; omega
  refine ⟨t,?_⟩
  rcases a.polarity rfl r with m|m
  · obtain ⟨j,p⟩ := S.exists_tip (S.ofAxis i)
    refine ⟨_,p,(m _ p).mpr ?_⟩
    rw [← p]; exact S.diff j
  · exact ⟨_,S.own _,(m _ (S.own _)).mpr rfl⟩

omit [Fintype V] in
theorem balanced (j : V) : g.velocity (S.tip j) + g.velocity (S.hub (S.tag j)) = 0 := by
  have v : S.ofAxis (S.hub (S.tag j)) = S.ofAxis (S.tip j) := S.own _
  by_cases c : E.dark (R.ofAxis (S.tip j))
  · have d : E.dark (R.ofAxis (S.hub (S.tag j))) := by
      by_contra e
      exact a.awake v.symm e c
    rw [(g.waits _).mpr c,(g.waits _).mpr d,zero_add]
  have n := a.awake v c
  have p := g.possible (S.tip j)
  have q := g.possible (S.hub (S.tag j))
  have r := mt (g.waits _).mp c
  have t := mt (g.waits _).mp n
  rcases a.polarity rfl c with m|m
  · have h := (g.falls _).mpr ((m _ rfl).mpr (S.diff j))
    have u := mt (g.falls _).mp (mt (m _ v).mp (not_ne_iff.mpr rfl))
    omega
  · have h := (g.falls _).mpr ((m _ v).mpr rfl)
    have u := mt (g.falls _).mp (mt (m _ rfl).mp (S.diff j))
    omega

end Oriented

end

end

end NR53.Skew.Hubs
