import FastLDMI.HI.Redirect

/-!
# All routes of the new block

The two base routes can have an arbitrary common part. Only a branch
suffix and the opposite route must be disjoint.
-/
namespace FastLDMI.HI
open LDMI Finset
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g i j u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {τ : V T I R → V T I R}

namespace Publication

theorem between (pub : Publication B C d u v X Y z f)
    (away : Disjoint B.known Y) (split : Disjoint (B.span P) M) :
    FirstEdge C.matrix C.rank (B.span P) M u v := by
  have sub : B.span P ⊆ B.known := filter_subset .. 
  apply pub.first (away.mono_left sub)
  intro i hi j hj _ lab eq
  have m := (B.mem_span.mp hi).2
  rw [eq] at m
  exact disjoint_left.mp split (B.mem_span.mpr ⟨pub.layout.old.marked lab,m⟩) hj

theorem routes (pub : Publication B C d u v (P ∪ Q) Y z f)
    (red : Redirect B C (P ∪ Q) Y H a e f τ)
    (away : Disjoint B.known Y) (split : Disjoint P Q)
    (sep : Disjoint D (B.span (P ∪ Q))) (room : H = D ∪ B.span (P ∪ Q))
    (base : ∀ i ∈ D, i ∈ B.active →
      ∃ U ⊆ D, Trace C.toFrame d B.used a e i U)
    (left : ∃ L ⊆ D, Wing B d C.toFrame B.used τ a e c u L P)
    (right : ∃ M ⊆ D, Wing B d C.toFrame B.used τ a e g v M Q)
    (fresh : ∀ i ∈ C.active, i ∉ B.active → i ∈ P ∪ Q)
    (hi : i ∈ H) (act : i ∈ C.active) : ∃ U ⊆ H, Trace C.toFrame d B.used a e i U := by
  obtain ⟨L,l,F⟩ := left
  obtain ⟨M,m,G⟩ := right
  rw [Board.span_union] at sep room
  have old := pub.layout.old
  have p : B.span P ⊆ H := by rw [room]; exact subset_union_left.trans subset_union_right
  have q : B.span Q ⊆ H := by rw [room]; exact subset_union_right.trans subset_union_right
  have n : D ⊆ H := by rw [room]; exact subset_union_left
  have lp : L ∪ B.span P ⊆ H := union_subset (l.trans n) p
  have mq : M ∪ B.span Q ⊆ H := union_subset (m.trans n) q
  by_cases former : i ∈ B.active
  · rw [room] at hi
    rcases mem_union.mp hi with t|t
    · obtain ⟨U,sub,h⟩ := base _ t former
      exact ⟨_,sub.trans n,h⟩
    rcases mem_union.mp t with t|t
    · obtain ⟨U,sub,h⟩ := F.retain old t former
      exact ⟨_,sub.trans lp,h⟩
    obtain ⟨U,sub,h⟩ := G.retain old t former
    exact ⟨_,sub.trans mq,h⟩
  have new := fresh i act former
  have dis := B.apart split
  obtain ⟨sp,sq⟩ := disjoint_union_right.mp sep
  rcases mem_union.mp new with x|x
  · have no := disjoint_union_right.mpr ⟨(sp.mono_left m).symm,dis⟩
    exact F.expose old G pub.matrix.alt pub.layout.inj no (pub.between away no) x
      (pub.reveal red new act) p mq
  have no := disjoint_union_right.mpr ⟨(sq.mono_left l).symm,dis.symm⟩
  exact G.expose old F pub.matrix.alt pub.layout.inj no (pub.swap.between away no) x
    (pub.swap.reveal red new act) q lp

end Publication
end FastLDMI.HI
