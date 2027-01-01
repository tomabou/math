import FastLDMI.HI.Branch

/-!
# Concatenating local routes on a branch

A rerouting map may change the first parent to an auxiliary tip.
Inside the branch it acts as identity. This common interface covers
the old table, the unaltered merge and the merge by an auxiliary pair.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B : Board T I R K} {G : Frame T I R K} {d n : ℕ}
    {a b c e g x y u v : V T I R} {P Q H Z : Finset (V T I R)}
    {k : Finset R} {τ : V T I R → V T I R}

structure Pass (B : Board T I R K) (P : Finset (V T I R)) (G : Frame T I R K)
    (d : ℕ) (k : Finset R) (τ : V T I R → V T I R) : Prop where
  fixed : ∀ i ∈ B.span P, τ i = i
  localPath : ∀ e ∈ P, ∀ i ∈ B.block e, i ∈ B.active →
    ∃ U ⊆ B.block e, Trace G d k (τ (B.parent e)) e i U

theorem Pass.restrict (h : Pass B P G d k τ) (sub : Q ⊆ P) : Pass B Q G d k τ := by
  refine ⟨?_,fun e he => h.localPath e (sub he)⟩
  intro i hi
  obtain ⟨q,m⟩ := B.mem_span.mp hi
  exact h.fixed _ (B.mem_span.mpr ⟨q,sub m⟩)

theorem Forest.pass (h : Forest B d) (sub : P ⊆ B.heads) :
    Pass B P B.toFrame d B.used id :=
  ⟨by simp,fun e he => (h.outer e (sub he)).routes⟩

namespace Branch
variable (s : Branch B c u P) (forest : Forest B n)
include s forest

theorem route (walk : Pass B P G d k τ) (he : e ∈ P) :
    ∃ U ⊆ B.span P, Trace G d k (τ (B.parent e)) e u U := by
  induction s with
  | nil => simp at he
  | @push u P s hu h ih =>
    obtain ⟨W,sw,w⟩ := walk.localPath _ (mem_insert_self ..) _ (forest.home hu) hu
    rw [Board.span_insert]
    rcases mem_insert.mp he with rfl|m
    · exact ⟨W,sw.trans subset_union_left,w⟩
    obtain ⟨U,su,z⟩ := ih (walk.restrict (subset_insert ..)) m
    have j := (s.cases'.resolve_left (fun l => by simp [l.1] at m)).1
    have f := walk.fixed (B.parent (B.owner u))
      (B.into (mem_insert_of_mem j) (forest.home s.finish))
    rw [f] at w
    have ne : B.owner u ∉ P := fun t => lt_irrefl _ ((s.lengths forest).2 _ t).2
    exact ⟨U ∪ W,union_subset (su.trans subset_union_right) (sw.trans subset_union_left),
      z.append w ((B.separate ne).symm.mono su sw)⟩

theorem continue_path (walk : Pass B P G d k τ)
    (start : Trace G d k a b (τ c) Z) (outside : Disjoint Z (B.span P)) :
    (∃ U ⊆ Z ∪ B.span P, Trace G d k a b (τ u) U) ∧
    ∀ i ∈ B.span P, i ∈ B.active → ∃ U ⊆ Z ∪ B.span P, Trace G d k a b i U := by
  induction s with
  | nil => exact ⟨⟨Z,subset_union_left,start⟩,by simp⟩
  | @push u P s hu h ih =>
    rw [Board.span_insert] at outside ⊢
    obtain ⟨dz,ds⟩ := disjoint_union_right.mp outside
    obtain ⟨⟨L,sl,l⟩,old⟩ := ih (walk.restrict (subset_insert ..)) ds
    have ne : B.owner u ∉ P := fun t => lt_irrefl _ ((s.lengths forest).2 _ t).2
    have extra : Z ∪ B.span P ⊆ Z ∪ (B.block (B.owner u) ∪ B.span P) :=
      union_subset_union Subset.rfl subset_union_right
    have run : ∀ i ∈ B.block (B.owner u), i ∈ B.active →
        ∃ U ⊆ Z ∪ (B.block (B.owner u) ∪ B.span P), Trace G d k a b i U := by
      intro i hi act
      obtain ⟨W,sw,w⟩ := walk.localPath _ (mem_insert_self ..) _ hi act
      have apart := disjoint_union_left.mpr ⟨dz,(B.separate ne).symm⟩
      exact ⟨L ∪ W,union_subset (sl.trans extra)
        (sw.trans (subset_union_left.trans subset_union_right)),l.append w (apart.mono sl sw)⟩
    constructor
    · rw [walk.fixed u (B.into (mem_insert_self ..) (forest.home hu))]
      exact run _ (forest.home hu) hu
    intro i hi act
    rcases mem_union.mp hi with hi | hi
    · exact run i hi act
    obtain ⟨U,sub,p⟩ := old _ hi act
    exact ⟨U,sub.trans extra,p⟩

theorem inside (h : u ∈ B.active) (e : P.Nonempty) : u ∈ B.span P := by
  have m := (s.cases'.resolve_left (fun a => by simp [a.1] at e)).1
  exact B.into m (forest.home h)

theorem subtree (e : P.Nonempty) : ∃ f ∈ P, B.parent f = c ∧
    ∀ i ∈ P, i ≠ f → B.rank c < B.height i := by
  obtain ⟨f,mem,p⟩ := s.first e
  refine ⟨f,mem,p,fun i hi ne => ?_⟩
  apply lt_of_le_of_ne ((s.lengths forest).2 _ hi).1
  intro eq
  exact ne (s.origin_unique forest hi mem ((forest.ranks eq.symm).trans p.symm))

end Branch
end FastLDMI.HI
