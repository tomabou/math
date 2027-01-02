import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A creation block may meet several retirement blocks. For the accounting
these intersections are kept separate. They are absent from the input
of the algorithms. A block number labels one consecutive part of *one*
chain, even for simultaneous operations on different chains.
-/
set_option autoImplicit false

namespace NR15.Flag
open Finset

abbrev Cell := ℕ × ℕ

/-- Within a mass band, `below i j` means that version `i` lies
below version `j` on its continuation chain. Only nodes below a common
node must be comparable. In particular, disjoint stacks and different
versions of the same physical flag are allowed. -/
structure Spine {ι : Type*} (nodes : Finset ι) (born gone : ι → ℕ)
    (below : ι → ι → Prop) : Prop where
  birth : ∀ i ∈ nodes, ∀ j ∈ nodes, born i = born j → below i j ∨ below j i
  death : ∀ i ∈ nodes, ∀ j ∈ nodes, gone i = gone j → below i j ∨ below j i
  chain : ∀ i ∈ nodes, ∀ j ∈ nodes, ∀ k ∈ nodes,
    below i k → below j k → below i j ∨ below j i
  order : ∀ i ∈ nodes, ∀ j ∈ nodes, below i j → born i ≤ born j ∧ gone j ≤ gone i

/-- Only this three-corner pattern is forbidden. Intersections on different
chains need not have globally nested lifetimes. -/
def NoCorner (s : Finset Cell) : Prop :=
  ∀ i j, (i,j) ∈ s → ∀ k, (i,k) ∈ s → j < k → ∀ l, (l,j) ∈ s → i ≤ l

def cells {ι : Type*} (nodes : Finset ι) (born gone : ι → ℕ) : Finset Cell :=
  nodes.image (fun u => (born u, gone u))

theorem Spine.noCorner {ι : Type*} {nodes : Finset ι} {born gone : ι → ℕ}
    {below : ι → ι → Prop} (h : Spine nodes born gone below) :
    NoCorner (cells nodes born gone) := by
  intro i j hij k hik hjk l hlj
  obtain ⟨x,hx,xij⟩ := mem_image.mp hij
  obtain ⟨y,hy,yik⟩ := mem_image.mp hik
  obtain ⟨z,hz,zlj⟩ := mem_image.mp hlj
  simp only [Prod.mk.injEq] at xij yik zlj
  by_contra! hl
  have yx : below y x := by
    rcases h.birth _ hx _ hy (by omega) with a|a
    · have := h.order _ hx _ hy a
      omega
    · exact a
  have zx : below z x := by
    rcases h.death _ hx _ hz (by omega) with a|a
    · have := h.order _ hx _ hz a
      omega
    · exact a
  rcases h.chain _ hy _ hz _ hx yx zx with a|a
  · have := h.order _ hy _ hz a
    omega
  · have := h.order _ hz _ hy a
    omega

def Last (s : Finset Cell) (x : Cell) : Prop :=
  ∀ k, (x.1,k) ∈ s → k ≤ x.2

theorem NoCorner.earliest {s : Finset Cell} (h : NoCorner s)
    {x : Cell} (hx : x ∈ s) (hl : ¬ Last s x) :
    ∀ l, (l,x.2) ∈ s → x.1 ≤ l := by
  unfold Last at hl
  push Not at hl
  obtain ⟨k,hk,hlt⟩ := hl
  exact h _ _ hx _ hk hlt

/-- The weights may vary by block. Zero-size and never-used blocks
are allowed. Unmarked openings and final retirements count as deaths. -/
theorem NoCorner.weight {s : Finset Cell} (h : NoCorner s)
    (A : Cell → ℕ) (B D : ℕ → ℕ)
    (hb : ∀ x ∈ s, A x ≤ B x.1) (hd : ∀ x ∈ s, A x ≤ D x.2) :
    (∑ x ∈ s, A x) ≤ (∑ i ∈ s.image Prod.fst, B i) + ∑ j ∈ s.image Prod.snd, D j := by
  classical
  rw [← sum_filter_add_sum_filter_not s (Last s) A]
  refine Nat.add_le_add ?_ ?_
  · let t := s.filter (Last s)
    have inj : Set.InjOn Prod.fst (t : Set Cell) := by
      intro x hx y hy xy
      obtain ⟨hx,ax⟩ := mem_filter.mp hx
      obtain ⟨hy,ay⟩ := mem_filter.mp hy
      refine Prod.ext xy (le_antisymm (ay _ ?_) (ax _ ?_))
      · rwa [← xy]
      · rwa [xy]
    calc
      _ ≤ ∑ x ∈ t, B x.1 := sum_le_sum fun x hx => hb _ (mem_filter.mp hx).1
      _ = ∑ i ∈ t.image Prod.fst, B i := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset (image_mono _ (filter_subset _ _))
  · let t := s.filter (fun x => ¬ Last s x)
    have inj : Set.InjOn Prod.snd (t : Set Cell) := by
      intro x hx y hy xy
      obtain ⟨hx,ax⟩ := mem_filter.mp hx
      obtain ⟨hy,ay⟩ := mem_filter.mp hy
      refine Prod.ext (le_antisymm (h.earliest hx ax _ ?_) (h.earliest hy ay _ ?_)) xy
      · rwa [xy]
      · rwa [← xy]
    calc
      _ ≤ ∑ x ∈ t, D x.2 := sum_le_sum fun x hx => hd _ (mem_filter.mp hx).1
      _ = ∑ j ∈ t.image Prod.snd, D j := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset (image_mono _ (filter_subset _ _))

def portions (s : Finset Cell) (i : ℕ) := s.filter (fun x => x.1 = i)

theorem sum_portions (s : Finset Cell) (f : Cell → ℕ) :
    (∑ i ∈ s.image Prod.fst, ∑ x ∈ portions s i, f x) = ∑ x ∈ s, f x :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem _ hx) _

theorem sum_capacity (s : Finset Cell) (A : ℕ → ℕ) :
    (∑ i ∈ s.image Prod.fst, A i * (portions s i).card) = ∑ x ∈ s, A x.1 := by
  rw [← sum_portions]
  refine sum_congr rfl fun i hi => ?_
  calc
    _ = ∑ _ ∈ portions s i, A i := by simp [mul_comm]
    _ = _ := sum_congr rfl fun x hx => congrArg A (mem_filter.mp hx).2.symm


/-- Each event label combines the clearing exchange with an individual
marked axis in it. At a fixed band the off-chain child, if any, is unique.
The map from event labels need only cover active off-chain children. -/
theorem sum_children {ι α : Type*} [DecidableEq ι] (s : Finset Cell)
    (child : Cell → Finset ι) (marks : Finset α) (address : α → Cell × ι)
    (hit : ∀ x ∈ s, ∀ u ∈ child x, ∃ m ∈ marks, address m = (x,u)) :
    (∑ x ∈ s, (child x).card) ≤ marks.card := by
  let taken := marks.image address
  have a (x : Cell) (hx : x ∈ s) :
      (child x).card ≤ (taken.filter (fun m => m.1 = x)).card := by
    refine card_le_card_of_injOn (fun i => (x,i)) ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_image.mpr (hit _ hx i hi),rfl⟩
    · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
  calc
    _ ≤ ∑ x ∈ s, (taken.filter (fun m => m.1 = x)).card := sum_le_sum a
    _ ≤ taken.card := by
      simpa only [card_eq_sum_ones] using
        (sum_fiberwise_eq_sum_filter taken s Prod.fst (fun _ => (1 : ℕ))).le.trans
          (sum_le_sum_of_subset (filter_subset _ _))
    _ ≤ _ := card_image_le

end NR15.Flag
