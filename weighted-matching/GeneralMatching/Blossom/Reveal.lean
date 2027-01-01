import GeneralMatching.Blossom.Thread

/-! 内側を開くとき、道の終点以外に付く既存のラベルを書き換える必要はない。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

variable {p q : Ports} {P : ℕ → Prop}

structure Reveal (B B' : Board) (S : Nodes) (z : ℕ) : Prop where
  roots : B'.R = B.R.erase z ∪ S
  dis : Disjoint B.R S
  keep : ∀ i e j, Arc B i e j → i ≠ z → j ≠ z → Arc B' i e j

structure Opened (B B' : Board) (s t : Paint) (S : Nodes) (z i e f k a b : ℕ)
    (p q : Ports) : Prop where
  reveal : Reveal B B' S z
  old : Hop B s i z f e k
  route : Detour B' S a b p q
  enter : Arc B' a e k
  leave : Arc B' i f b
  child : t i = out b
  data : Written t (strandLabels e b f p q)
  stay : ∀ u ∈ B.R, u ≠ z → u ≠ i → t u = s u

namespace Opened
variable (o : Opened B B' s t S z i e f k a b p q)
include o

theorem direction (h : u ∈ light B s) : Outer t u := by
  by_cases eq : u = i
  · subst u; exact outer_iff.mpr (.inr ⟨_,o.child⟩)
  obtain ⟨hr,ho⟩ := mem_light.mp h
  rw [Outer,o.stay _ hr (fun he => not_outer o.old.inner (he ▸ ho)) eq]; exact ho

theorem follow (step : Taught B' t P) (base : P k) :
    P i ∧ (∀ x ∈ S, Healthy B' t P x) ∧ Linked B' t i := by
  obtain ⟨p1,p2⟩ := o.data.append
  obtain ⟨a',b',h⟩ := o.route.rest
  have side := intervals h o.route.pairs p2
  obtain ⟨w,hi,v⟩ := thread o.route.trail o.route.even o.enter o.leave p1 rfl o.child
    (o.direction o.old.parent_mem) step base
  refine ⟨w,?_,v⟩
  intro x hx
  rw [←o.route.cover,mem_insert,mem_union,List.mem_toFinset,List.mem_toFinset] at hx
  rcases hx with rfl|h|h
  · exact hi _ List.mem_cons_self
  · exact hi _ (List.mem_cons_of_mem _ h)
  obtain ⟨_,_,eq,_⟩ := side x h
  exact ⟨.inl (side x h),by simp [Outer,eq,waitFor]⟩

theorem live : (∀ x ∈ S, Linked B' t x) ∧ Linked B' t i := by
  have r := o.follow (P:=fun _ => True) (fun _ _ _ _ _ _ _ => trivial) trivial
  exact ⟨fun x hx => (r.2.1 x hx).1,r.2.2⟩

theorem shift (h : Hop B s u v x g j) (ne : v ≠ z) : Hop B' t u v x g j := by
  have vu : v ≠ i := fun eq => not_outer h.inner (eq.symm ▸ o.old.outer)
  have uz : u ≠ z := fun eq => not_outer o.old.inner (eq ▸ h.outer)
  have jz : j ≠ z := fun eq => not_outer o.old.inner (eq ▸ h.parent)
  have ui : u ≠ i := by rintro rfl; exact ne (h.unique o.old).1
  exact ⟨o.reveal.keep _ _ _ h.enter uz ne,o.reveal.keep _ _ _ h.leave ne jz,
    (o.stay _ h.enter.right ne vu).trans h.label,(o.stay _ h.enter.left uz ui).trans h.child,
    o.direction h.parent_mem⟩

theorem waiting (w : Waiting B s u) : Waiting B' t u := by
  obtain ⟨g,v,a,h,b⟩ := w
  have n : Far s u := far_iff.mpr ⟨_,a⟩
  have m : Far s v := far_iff.mpr ⟨_,b⟩
  have x := (o.old.inner.ne_far n).symm
  have y := (o.old.inner.ne_far m).symm
  exact ⟨_,_,(o.stay _ h.left x (o.old.outer.ne_far n).symm).trans a,
    o.reveal.keep _ _ _ h x y,(o.stay _ h.right y (o.old.outer.ne_far m).symm).trans b⟩

theorem starts : free B' t = free B s := by
  ext u
  rw [mem_free,mem_free,o.reveal.roots]
  by_cases eq : u = i
  · subst u; simp [o.child,o.old.child,start,out]
  by_cases eq' : u = z
  · subst u
    have no := disjoint_left.mp o.reveal.dis o.old.enter.right
    simp [no,o.old.label,start,fork]
  constructor
  · rintro ⟨h,e⟩
    have hr := (mem_erase.mp ((mem_union.mp h).resolve_right fun v =>
      (o.live.1 _ v).covered e)).2
    exact ⟨hr,(o.stay _ hr eq' eq).symm.trans e⟩
  · rintro ⟨hr,e⟩
    exact ⟨mem_union_left _ (mem_erase.mpr ⟨eq',hr⟩),(o.stay _ hr eq' eq).trans e⟩


theorem ground (h : Forest B s) : Ground B' t := by
  intro P base step
  have reach : ∀ u ∈ B.R, Outer s u → P u := by
    apply h.ground
    · intro u hu w
      have hs := (mem_free (s:=s) (B:=B) (i:=u)).mpr ⟨hu,w⟩
      rw [←o.starts,mem_free] at hs
      exact base u hs.1 hs.2
    · intro u v w y x r px
      by_cases ne : v = z
      · subst v
        have eq := r.same o.old
        subst u
        have eq := (r.unique o.old).2.2.2
        subst x
        exact (o.follow step px).1
      exact step _ _ _ _ _ (o.shift r ne) px
  intro u hu w
  rw [o.reveal.roots] at hu
  rcases mem_union.mp hu with ht|ht
  · obtain ⟨ne,hr⟩ := mem_erase.mp ht
    by_cases hi : u = i
    · subst u; exact reach _ hr o.old.outer
    rw [Outer,o.stay _ hr ne hi] at w
    exact reach _ hr w
  exact ((o.follow step (reach k o.old.leave.right o.old.parent)).2.1 u ht).2 w

theorem legal (h : Legal B s d) : Legal B' t d := by
  refine ⟨Forest.of_linked ?_ (o.ground h.toForest),by rw [o.starts,h.count]⟩
  intro u hu
  rw [o.reveal.roots] at hu
  rcases mem_union.mp hu with ht|ht
  · obtain ⟨ne,hr⟩ := mem_erase.mp ht
    by_cases hi : u = i
    · subst u; exact .inr o.live.2
    rcases cases_label (s u) with m|⟨v,m⟩|⟨x,y,m⟩|⟨x,m⟩
    · exact .inl ((o.stay _ hr ne hi).trans m)
    · obtain ⟨_,_,_,r⟩ := h.up _ hr _ m
      have nv : v ≠ z := by rintro rfl; exact hi (r.same o.old)
      exact .inr (.inr (.inr ⟨_,_,_,_,o.shift r nv⟩))
    · obtain ⟨_,_,r⟩ := h.pair _ hr _ _ m
      exact .inr (.inr (.inl ⟨_,_,_,_,o.shift r ne⟩))
    · obtain ⟨_,r,w⟩ := h.wait _ hr _ m
      exact .inr (.inl (o.waiting ⟨_,_,m,r,w⟩))
  exact .inr (o.live.1 _ ht)


end Opened
end
end GM.Search

