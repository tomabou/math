import FastLDMI.HI.Discover
import FastLDMI.HI.Attach
import FastLDMI.HI.Coalesce
import FastLDMI.HI.Grades

/-!
# All non-root blocks have a bud

Immediate contraction on every discovery ensures every current block
other than a singleton contains a real pair and has one unlabelled bud.
Its tip has exactly the level of its parent.
-/
namespace FastLDMI.HI
open LDMI Finset

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ}
    {a b c e f g i u v x y z : V T I R} {H X Y P Q D L M : Finset (V T I R)}
    {j : R} {k : I}

structure Canopy (B : Board T I R K) (d : ℕ) : Prop extends Forest B d where
  grown : ∀ e ∈ B.heads, Grown e (B.block e)
  inhabited : ∀ e ∈ B.heads, ∃ i, fst i ∈ B.block e
  tips_equal : ∀ j, bud j ∈ B.heads → B.level (tip j) = B.level (B.parent (bud j))

namespace Canopy
variable (h : Canopy B d)
include h

theorem aux (m : e ∈ B.heads) : ∃ j ∈ B.used, e = bud j := by
  obtain ⟨j,s,k,eq,_,_⟩ := h.grown _ m
  exact ⟨j,mem_bud.mp (eq ▸ (B.mem_head.mp m).1),eq⟩

theorem pair (he : e ∈ B.heads) : fst k ∈ B.block e ↔ snd k ∈ B.block e := by
  obtain ⟨s,j,q⟩ := (h.outer _ he).paired
  rw [q]; simp

theorem auxiliary (he : e ∈ B.heads) : bud j ∈ B.block e ↔ tip j ∈ B.block e := by
  obtain ⟨s,k,q⟩ := (h.outer _ he).paired
  rw [q]; simp

theorem contains_tip (he : bud j ∈ B.heads) : tip j ∈ B.block (bud j) :=
  (h.auxiliary he).mp (h.outer _ he).link.entrance

theorem real_live (m : k ∈ B.seen) : fst k ∈ B.assigned ∧ snd k ∈ B.assigned := by
  have ok (x : V T I R) (known : x ∈ B.known) (n : ∀ r, x ≠ bud r) : x ∈ B.assigned := by
    by_contra no
    obtain ⟨j,_,eq⟩ := h.aux (B.mem_head.mpr ⟨known,no⟩)
    exact n _ eq
  exact ⟨ok _ (mem_fst.mpr m) (by simp [fst,bud]),
    ok _ (mem_snd.mpr m) (by simp [snd,bud])⟩

theorem member (hi : i ∈ B.assigned) (n : ¬ AtRoot i) : B.owner i ∈ B.heads :=
  (h.named _ (h.marked hi)).resolve_left n

theorem interior (he : e ∈ B.heads) (m : i ∈ B.block e) (ne : i ≠ e) :
    B.level (B.parent e) ≤ B.level i ∧ B.level i + B.level (B.parent e) ≤ d := by
  have o := h.outer _ he
  have prior : ∀ j ∈ B.block e, j ∈ B.assigned → B.level (B.parent e) ≤ B.level j := by
    intro j hj lab
    exact h.order _ (h.live o.parent) _ lab
      (o.above _ hj (B.label_ne lab he)).le
  have lab := o.contents _ m ne
  refine ⟨prior _ m lab,?_⟩
  by_cases lt : d+1 < 2 * B.level i
  · obtain ⟨j,hj,labj,_,sum⟩ := h.high _ lab lt
    rw [(B.mem_block.mp m).2] at hj
    exact (Nat.add_le_add_left (prior _ hj labj) _).trans sum
  have := o.early
  omega

theorem room_full (ne : P.Nonempty) (sub : P ⊆ B.heads) :
    ∃ k, fst k ∈ B.span P := by
  obtain ⟨e,m⟩ := ne
  obtain ⟨k,ok⟩ := h.inhabited _ (sub m)
  exact ⟨k,B.into m ok⟩

theorem proper (m : e ∈ B.heads) : ProperCut B.used ((B.block e).erase e) := by
  obtain ⟨r,s,k,rfl,mem,eq⟩ := h.grown _ m
  obtain ⟨j,used,q⟩ := h.aux m
  have jr : r = j := by simpa [bud] using q
  subst j
  have sub : k ⊆ B.used := by
    intro i hi
    have a : tip i ∈ B.block (bud r) := by rw [eq]; exact mem_tip.mpr hi
    exact mem_tip.mp (B.mem_block.mp a).1
  refine ⟨r,s,k.erase r,used,(erase_subset ..).trans sub,notMem_erase _ _,?_⟩
  rw [eq]
  ext i
  rcases i with _|((_|_)|(_|_)) <;> simp [slots,bud,tip]
  grind

end Canopy
end FastLDMI.HI
