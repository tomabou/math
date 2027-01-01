import FastLDMI.Blocking.Register

/-! Identify the two sides of each rectangular block. Grade k supplies
the rows. The opposite endpoints paired with grade k+1 supply the
columns. No cross-block contacts are possible. -/

namespace FastLDMI.Blocking.Root
open LDMI Finset

variable {U K : Type} [Field K] [DecidableEq U]
    {G : Records U K} {S X Y J Q : Finset U} {d k n m : ℕ} {i j : U}
    {s : Shape n} {a : s.Tape U} {w : Web K s} {f : Fin m → U}
    {P : s.Slice → Finset U}

def tile (G : Records U K) (g : Fin n → U) (f : Fin m → U) :=
  fun i j => G.A (g i) (G.m (f j))

def keys (G : Records U K) (g : Fin n → U) (f : Fin m → U) : Fin n ⊕ Fin m → U :=
  Sum.elim g (G.m ∘ f)

structure Laid (G : Records U K) (S : Finset U) (d k : ℕ) (a : s.Tape U)
    (w : Web K s) (P : s.Slice → Finset U) : Prop where
  frame : Frame G S d
  info : Registered G S k a
  strips : Strips G.A s w P
  complete : ∀ x, P x ∪ (s.top x).image (s.lastKey a) = both G (s.printed a x)
  interval : ∀ x, ∀ i ∈ P x, G.g i < k ∨ 2*d-k < G.g i

namespace Laid

theorem base (b : Frame G S d) (v : Names f (band G S 0)) :
    Laid (s:=.base m) G S d 0 f (fun _ => true) (fun _ => ∅) := by
  refine ⟨b,Registered.init b v,.base _ (fun _ => rfl),?_,by simp⟩
  intro x
  have h : Names f S := b.start.1 ▸ v
  have r := b.external.mono_left (h.subset x)
  change ∅ ∪ Finset.image f x = both G (Finset.image f x)
  simp only [both,disjoint_iff_inter_eq_empty.mp r,image_empty,union_empty,empty_union]

variable (r : Laid G S d k a w P) (c : k < d) (v : Names f (band G S (k+1)))
include r

theorem row (i : Fin n) : G.g (s.lastKey a i) = k :=
  (mem_filter.mp (r.info.cap.into i)).2

include v

theorem col (j : Fin m) : G.g (G.m (f j)) = 2*d-k :=
  (r.frame.step (v.into j)).2.2.2

theorem low (y : Finset (Fin m)) : y.image f ⊆ G.E := by
  intro i h; exact (r.frame.step (v.subset y h)).1

omit r v in
theorem image_keys (x : Finset (Fin n)) (y : Finset (Fin m)) :
    (x.disjSum y).image (keys G (s.lastKey a) f) =
      x.image (s.lastKey a) ∪ (y.image f).image G.m := by
  ext i
  rw [mem_image,mem_union,mem_image,mem_image]
  constructor
  · rintro ⟨j|j,h,rfl⟩
    · exact .inl ⟨j,by simpa using h,rfl⟩
    exact .inr ⟨f j,mem_image_of_mem _ (by simpa using h),rfl⟩
  rintro (⟨j,h,rfl⟩|⟨j,h,rfl⟩)
  · exact ⟨.inl j,by simpa using h,rfl⟩
  obtain ⟨k,u,rfl⟩ := mem_image.mp h
  exact ⟨.inr k,by simpa using u,rfl⟩

include c

theorem distinct : Function.Injective (keys G (s.lastKey a) f) := by
  have ne (i : Fin n) (j : Fin m) : s.lastKey a i ≠ G.m (f j) := by
    intro h
    have x := r.row i
    rw [h,r.col v j] at x
    omega
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (r.info.cap.inj h)
  · exact False.elim (ne i j h)
  · exact False.elim (ne j i h.symm)
  have e : G.m (f i) = G.m (f j) := h
  replace e := congrArg G.m e
  rw [G.paired.inv (r.frame.step (v.into i)).1,G.paired.inv (r.frame.step (v.into j)).1] at e
  exact congrArg Sum.inr (v.inj e)

theorem diagonal (i j : Fin n ⊕ Fin m) :
    G.A (keys G (s.lastKey a) f i) (keys G (s.lastKey a) f j) =
      rect (tile G (s.lastKey a) f) i j := by
  have e := r.frame.even
  rcases i with i|i <;> rcases j with j|j
  · exact G.zero (by change G.g (s.lastKey a i)+G.g (s.lastKey a j) ≠ _;
                     rw [r.row,r.row]; omega)
  · rfl
  · exact G.alt.skew _ _
  exact G.zero (by change G.g (G.m (f i))+G.g (G.m (f j)) ≠ _
                   rw [r.col v,r.col v]; omega)

theorem disjoint (x : s.Slice) (i : U) (h : i ∈ P x) (j : Fin n ⊕ Fin m) :
    G.A i (keys G (s.lastKey a) f j) = 0 := by
  have := r.interval x i h
  have := r.frame.even
  apply G.zero
  rcases j with j|j
  · change G.g i + G.g (s.lastKey a j) ≠ _
    rw [r.row]; omega
  change G.g i + G.g (G.m (f j)) ≠ _
  rw [r.col v]; omega

theorem step :
    Laid (s:=s.step m) G S d (k+1) (a,f) (w,tile G (s.lastKey a) f)
      (fun x => P x.1 ∪ ((s.top x.1).disjSum x.2).image (keys G (s.lastKey a) f)) := by
  refine ⟨r.frame,r.info.next r.frame v,
    .link r.strips _ _ (r.distinct c v) (r.diagonal c v) (r.disjoint c v),?_,?_⟩
  · rintro ⟨x,y⟩
    rw [Shape.top,Shape.printed,Shape.lastKey]
    dsimp only
    rw [image_keys,← union_assoc,r.complete,both_union]
    have e : both G (y.image f) = y.image f ∪ (y.image f).image G.m := by
      rw [both,inter_eq_left.mpr (r.low v y)]
    rw [e]
    ac_rfl
  intro x i h
  rcases mem_union.mp h with p|p
  · have := r.interval x.1 _ p
    omega
  obtain ⟨j|j,_,rfl⟩ := mem_image.mp p
  · exact .inl (by change G.g (s.lastKey a j) < _; rw [r.row]; omega)
  exact .inr (by change _ < G.g (G.m (f j)); rw [r.col v]; omega)

end Laid
end FastLDMI.Blocking.Root
