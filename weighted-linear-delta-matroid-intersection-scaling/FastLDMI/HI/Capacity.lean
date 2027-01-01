import FastLDMI.HI.Event

/-!
# Linear event count and strict growth on real pairs

A discovery introduces a new real pair and a single new block. Each
ordinary event covers at least two current blocks. Consequently one
unit can be charged for the event and a second unit, when necessary,
for the change in block count.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R} {k : I}

namespace Event
variable (step : Event B d C H e a)
include step

theorem arity :
    (B.heads ∩ H = ∅ ∧ C.seen.card = B.seen.card+1) ∨
    (2 ≤ (B.heads ∩ H).card ∧ C.seen = B.seen) := by
  cases step with
  | @discover i c g u j h f =>
    have dis := (h.virgin f).symm.mono_left (sdiff_subset (s := B.known) (t := B.assigned))
    exact .inl ⟨disjoint_iff_inter_eq_empty.mp dis,card_insert_of_notMem h.unseen⟩
  | @merge u v c g P Q h n s =>
    have lab := (h.inherited n).1
    have t : insert (B.owner c) (P ∪ Q) ⊆
        B.heads ∩ (B.block (B.owner c) ∪ B.span (P ∪ Q)) := by
      apply subset_inter
      · exact insert_subset lab h.heads
      exact insert_subset (mem_union_left _ (h.forest.outer _ lab).link.entrance)
        ((h.forest.named_in h.heads).trans subset_union_right)
    refine .inr ⟨le_trans ?_ (card_le_card t),rfl⟩
    rw [card_insert_of_notMem h.free]
    have := card_pos.mpr h.occupied
    omega
  | tie h =>
    refine .inr ⟨h.two rfl |>.trans (card_le_card ?_),rfl⟩
    apply subset_inter h.heads
    exact (h.forest.named_in h.heads).trans ((subset_insert ..).trans (subset_insert ..))

theorem consumes (hf : f ∈ B.heads) (mem : f ∈ H) :
    ∃ i ∈ B.heads, i ∈ H ∧ i ≠ f := by
  have m := mem_inter.mpr ⟨hf,mem⟩
  have k := step.arity.resolve_left (fun z => by rw [z.1] at m; simp at m)
  have large : ((B.heads ∩ H).erase f).Nonempty := by
    rw [← card_pos,card_erase_of_mem m]; omega
  obtain ⟨i,hi⟩ := large
  obtain ⟨n,t⟩ := mem_erase.mp hi
  exact ⟨i,(mem_inter.mp t).1,(mem_inter.mp t).2,n⟩

theorem counts : 1 + C.heads.card + 2 * B.seen.card ≤ B.heads.card + 2 * C.seen.card := by
  have no : e ∉ B.heads \ H := fun t => (mem_sdiff.mp t).2 step.claim.entry
  rw [step.claim.heads,card_insert_of_notMem no]
  have k := card_sdiff_add_card_inter B.heads H
  rcases step.arity with ⟨empty,sz⟩|⟨large,same⟩
  · rw [empty,card_empty] at k
    omega
  rw [same]
  omega

theorem used_count : C.used.card ≤ B.used.card + 1 := by
  cases step with
  | discover | tie => exact card_insert_le ..
  | merge => exact Nat.le_succ _

theorem contains (hf : f ∈ B.heads) (m : f ∈ H) : B.block f ⊆ H := by
  have k := step.claim.coarsen _ m (B.mem_head.mp hf).1
  rw [(step.advance.old.outer _ hf).fixed] at k
  exact k

theorem excludes (hf : f ∈ B.heads) (m : f ∉ H) : Disjoint (B.block f) H :=
  disjoint_left.mpr fun _ hi => step.install.out hf m hi

theorem interior_contains (old : Canopy B d) (hf : f ∈ B.heads) (m : f ∈ H) :
    (B.block f).erase f ⊆ H.erase e := by
  intro i hi
  obtain ⟨ne,k⟩ := mem_erase.mp hi
  have n : i ≠ e := fun eq => step.claim.latent (eq ▸ (old.outer _ hf).contents _ k ne)
  exact mem_erase.mpr ⟨n,step.contains hf m k⟩

theorem grows (old : Canopy B d) (hf : f ∈ B.heads) (m : f ∈ H) :
    ∃ i, fst i ∈ H.erase e ∧ fst i ∉ B.block f := by
  obtain ⟨g,hg,mem,ne⟩ := step.consumes hf m
  obtain ⟨i,hi⟩ := old.inhabited _ hg
  obtain ⟨r,_,_,eq,_⟩ := step.grown
  have n : fst (T := T) (R := R) i ≠ e := by simp [eq,fst,bud]
  exact ⟨i,mem_erase.mpr ⟨n,step.contains hg mem hi⟩,
    fun l => ne ((B.mem_block.mp hi).2.symm.trans (B.mem_block.mp l).2)⟩

end Event
end FastLDMI.HI
