import FastLDMI.HI.Canopy

/-!
# Exact updates at discovery and ordinary contraction

An event records the concrete new board and the one newly created
block. No route, forest witness or traversal history is returned by
the program. These objects are used only by the proofs.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R} {k : I}

inductive Event (B : Board T I R K) (d : ℕ) :
    Board T I R K → Finset (V T I R) → V T I R → V T I R → Prop where
  | discover {i c g u j} (h : Visit B d i c g u) (fresh : j ∉ B.used) :
      Event B d (B.openDouble d i j c g u)
        (insert (bud j) (insert (tip j) {g,u})) (bud j) c
  | merge {u v c g P Q} (h : Joint B d u v c g P Q) (ne : c ≠ g)
      (small : ∀ x, B.rank x < Fintype.card (V T I R)) :
      Event B d (B.coalesce d u v c (P ∪ Q))
        (B.block (B.owner c) ∪ B.span (P ∪ Q)) (B.owner c) (B.parent (B.owner c))
  | tie {u v c P Q j f} (h : Joint B d u v c c P Q) (fresh : j ∉ B.used)
      (hf : f ∈ P) (pf : B.parent f = c)
      (small : ∀ x, B.rank x < Fintype.card (V T I R)) :
      Event B d (B.attach d u v c f (P ∪ Q) j)
        (insert (bud j) (insert (tip j) (B.span (P ∪ Q)))) (bud j) c

namespace Event
variable (step : Event B d C H e a)
include step

theorem install : Install B C H e a d := by
  cases step with
  | discover h f => exact h.double_install f
  | merge h n s => exact h.flat_install n s
  | tie h t u p s => exact h.tie_install t u p s

theorem claim : Claim B C H e a := step.install.claim

theorem advance : Advance B C d := step.install.advance

theorem forest : Forest C d := by
  cases step with
  | discover h f => exact h.double f
  | merge h n s => exact h.coalesce n s
  | tie h t u p s => exact h.attach t u p s

theorem small (x : V T I R) : C.rank x < Fintype.card (V T I R) := by
  cases step with
  | discover h f => exact (h.double_layout f).small' x
  | merge h n s => exact (h.flat_layout n s).small' x
  | @tie u v c P Q j f h t _ _ s => exact (h.tie_layout t s f).small' x

theorem grown : Grown e H := by
  cases step with
  | @discover i c g u j h fresh => exact ⟨j,{i},{j},rfl,mem_singleton_self _,h.doubled j⟩
  | merge h n => exact h.old_room n
  | tie h => exact h.shared_shape _

theorem inhabitants (old : Canopy B d) : ∃ i, fst i ∈ H := by
  cases step with
  | @discover i c g u j h fresh =>
    exact ⟨i,by rw [h.doubled]; simp⟩
  | merge h n =>
    obtain ⟨i,hi⟩ := old.room_full h.occupied h.heads
    exact ⟨i,mem_union_right _ hi⟩
  | tie h =>
    obtain ⟨i,hi⟩ := old.room_full h.occupied h.heads
    exact ⟨i,mem_insert_of_mem (mem_insert_of_mem hi)⟩

theorem used : B.used ⊆ C.used := by
  cases step with
  | discover | tie => exact subset_insert ..
  | merge => exact Subset.rfl

theorem seen : B.seen ⊆ C.seen := by
  cases step with
  | discover => exact subset_insert ..
  | merge | tie => exact Subset.rfl

theorem new_tip (old : Canopy B d) (eq : bud j = e) : C.level (tip j) = C.level a := by
  have adv := step.advance
  cases step with
  | @discover i c g u r h f =>
    have l : j = r := by simpa [bud] using eq
    subst j
    exact (h.double_raised f).same.trans (adv.level _ (old.live h.live)).symm
  | @tie u v c P Q r g h t x p s =>
    have l : j = r := by simpa [bud] using eq
    subst j
    exact (h.tie_raised t x p s).same.trans (adv.level _ (old.live h.fork.left.start)).symm
  | merge h n =>
    have mem := (h.inherited n).1
    rw [← eq] at mem ⊢
    have t := (old.tips _ (mem_bud.mp (B.mem_head.mp mem).1)).1
    rw [adv.level _ t,adv.level _ (old.live (old.outer _ mem).parent),old.tips_equal _ mem]

theorem canopy (old : Canopy B d) : Canopy C d := by
  have p := step.claim
  refine ⟨step.forest,?_,?_,?_⟩
  · intro z m
    rw [p.heads] at m
    rcases mem_insert.mp m with rfl|k
    · rw [p.room old.toForest]; exact step.grown
    obtain ⟨he,ne⟩ := mem_sdiff.mp k
    rw [step.install.old_block he ne]; exact old.grown _ he
  · intro z m
    rw [p.heads] at m
    rcases mem_insert.mp m with rfl|k
    · rw [p.room old.toForest]; exact step.inhabitants old
    obtain ⟨he,ne⟩ := mem_sdiff.mp k
    rw [step.install.old_block he ne]; exact old.inhabited _ he
  intro r m
  rw [p.heads] at m
  rcases mem_insert.mp m with l|k
  · have link : C.parent (bud r) = a := by rw [l,p.name]
    rw [link]; exact step.new_tip old l
  obtain ⟨he,ne⟩ := mem_sdiff.mp k
  have t := (old.tips _ (mem_bud.mp (B.mem_head.mp he).1)).1
  rw [p.parent ne,step.advance.level _ t,
    step.advance.level _ (old.live (old.outer _ he).parent),old.tips_equal _ he]

end Event
end FastLDMI.HI
