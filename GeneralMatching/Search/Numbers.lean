import GeneralMatching.Search.Board

/-! 内側と始点以外の外側は一対一に対応する。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}

theorem free_sub (B : Board) (s : Paint) : free B s ⊆ light B s := by
  intro i hi
  obtain ⟨h,e⟩ := mem_free.mp hi
  exact mem_light.mpr ⟨h,outer_iff.mpr (.inl e)⟩

theorem disjoint : Disjoint (light B s) (dark B s) :=
  disjoint_left.mpr fun _ hi hj => not_outer (mem_dark.mp hj).2 (mem_light.mp hi).2

theorem union_all (B : Board) (s : Paint) : (light B s ∪ dark B s) ∪ far B s = B.R := by
  ext i
  simp only [mem_union,mem_light,mem_dark,mem_far]
  constructor
  · tauto
  intro hi
  rcases cases_label (s i) with h|⟨e,h⟩|⟨e,f,h⟩|⟨e,h⟩
  · exact .inl (.inl ⟨hi,outer_iff.mpr (.inl h)⟩)
  · exact .inl (.inl ⟨hi,outer_iff.mpr (.inr ⟨e,h⟩)⟩)
  · exact .inl (.inr ⟨hi,inner_iff.mpr ⟨e,f,h⟩⟩)
  · exact .inr ⟨hi,far_iff.mpr ⟨e,h⟩⟩

theorem card_all (B : Board) (s : Paint) :
    B.R.card = (light B s).card + (dark B s).card + (far B s).card := by
  have dis : Disjoint (light B s ∪ dark B s) (far B s) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rcases mem_union.mp hi with h|h
    · exact (mem_light.mp h).2.ne_far (mem_far.mp hj).2 rfl
    · exact (mem_dark.mp h).2.ne_far (mem_far.mp hj).2 rfl
  exact (congrArg Finset.card (union_all B s)).symm.trans
    (by rw [card_union_of_disjoint dis,card_union_of_disjoint disjoint])

theorem Hop.linked (h : Hop B s i j f e k) : i ∈ light B s \ free B s := by
  refine mem_sdiff.mpr ⟨h.child_mem,?_⟩
  simp [mem_free,h.child,out,start]

theorem Forest.lift (h : Forest B s) (hi : i ∈ light B s \ free B s) :
    ∃ j f e k, Hop B s i j f e k := by
  obtain ⟨w,r⟩ := mem_sdiff.mp hi
  obtain ⟨v,o⟩ := mem_light.mp w
  obtain ⟨j,hj⟩ := (outer_iff.mp o).resolve_left (fun e => r (mem_free.mpr ⟨v,e⟩))
  exact ⟨j,h.up i v j hj⟩

theorem Forest.children (h : Forest B s) :
    (light B s \ free B s).card = (dark B s).card := by
  let m := fun i => (s i).2.getD 0
  have mid {i j f e k : ℕ} (q : Hop B s i j f e k) : m i = j := by unfold m; rw [q.child]; rfl
  apply card_bij (fun i _ => m i)
  · intro i hi
    obtain ⟨_,_,_,_,a⟩ := h.lift hi
    rw [mid a]; exact a.mid_mem
  · intro i hi i' hi' eq
    obtain ⟨j,_,_,_,a⟩ := h.lift hi
    obtain ⟨j',_,_,_,b⟩ := h.lift hi'
    have : j = j' := (mid a).symm.trans (eq.trans (mid b))
    subst j'; exact a.same b
  · intro j hj
    obtain ⟨w,x⟩ := mem_dark.mp hj
    obtain ⟨e,f,eq⟩ := inner_iff.mp x
    obtain ⟨_,_,a⟩ := h.pair _ w _ _ eq
    exact ⟨_,a.linked,mid a⟩

theorem Legal.balance (h : Legal B s d) : (light B s).card = (dark B s).card + d := by
  have := h.children
  have := card_le_card (free_sub B s)
  rw [card_sdiff_of_subset (free_sub B s)] at *
  rw [←h.count]; omega

def singles (B : Board) (s : Paint) := (far B s).filter fun i => B.g.a ((s i).1.getD 0) = i

theorem Forest.idle (h : Forest B s) (hi : i ∈ far B s) :
    ∃ e j, s i = waitFor e ∧ Arc B i e j ∧ s j = waitFor e := by
  obtain ⟨a,b⟩ := mem_far.mp hi
  obtain ⟨e,he⟩ := far_iff.mp b
  obtain ⟨j,r,t⟩ := h.wait _ a _ he
  exact ⟨e,j,he,r,t⟩

theorem Forest.halves (h : Forest B s) : (far B s).card = 2*(singles B s).card := by
  let m := fun i => B.g.b ((s i).1.getD 0)
  have edge {i} (hi : i ∈ singles B s) :
      ∃ e, s i = waitFor e ∧ s (m i) = waitFor e ∧ Arc B i e (m i) ∧ B.g.a e = i := by
    obtain ⟨ha,hb⟩ := mem_filter.mp hi
    obtain ⟨e,j,a,b,c⟩ := h.idle ha
    rw [a] at hb
    change B.g.a e = i at hb
    have eq : m i = j := by
      unfold m; rw [a]
      exact (show B.g.b e = j from
        (b.edge.resolve_right fun f => b.ne (hb.symm.trans f.2)).2)
    rw [eq]; exact ⟨e,a,c,b,hb⟩
  have same : (singles B s).card = (far B s \ singles B s).card := by
    apply card_bij (fun i _ => m i)
    · intro i hi
      obtain ⟨e,a,c,b,t⟩ := edge hi
      refine mem_sdiff.mpr ⟨mem_far.mpr ⟨b.right,far_iff.mpr ⟨_,c⟩⟩,fun k => ?_⟩
      have eq := (mem_filter.mp k).2
      rw [c] at eq; exact b.ne (t.symm.trans eq)
    · intro i hi j hj eq
      obtain ⟨e,a,c,b,t⟩ := edge hi
      obtain ⟨f,_,r,_,u⟩ := edge hj
      rw [eq] at c
      have e' : e = f := by simpa [waitFor] using c.symm.trans r
      exact t.symm.trans (e'.symm ▸ u)
    · intro j hj
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
      obtain ⟨e,i,a,b,c⟩ := h.idle ha
      have eq := b.edge.resolve_left (fun k => hb (mem_filter.mpr ⟨ha,by rw [a]; exact k.1⟩))
      exact ⟨i,mem_filter.mpr ⟨mem_far.mpr ⟨b.right,far_iff.mpr ⟨_,c⟩⟩,by rw [c]; exact eq.2⟩,
        by unfold m; rw [c]; exact eq.1⟩
  rw [card_sdiff_of_subset (show singles B s ⊆ far B s from filter_subset ..)] at same
  omega

end
end GM.Search

