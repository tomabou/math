import GeneralMatching.Blossom.WeaveCode

/-! 双対価格。変化するのは根のみ。内部辺の負担額には影響しない。 -/
namespace GM.Search
open Finset
noncomputable section

def board (F : Tree) (G : Network) (y : ℕ → ℝ) : Board :=
  ⟨F.R,upper F G.toEnds,G.E.filter fun e => charge F G.toEnds y e = G.w e⟩

structure Sound (F : Tree) (G : Network) (K : Cycles) (y : ℕ → ℝ) : Prop extends Design F G K where
  dual : Dual F G G.w y
  links_ok : ∀ e ∈ links F K, Tight F G.toEnds G.w y e

structure Scene (F : Tree) (G : Network) (K : Cycles) (y : ℕ → ℝ) (s : Paint) (d : ℕ) : Prop
    extends Sound F G K y where
  legal : Legal (board F G y) s d

def margin (F : Tree) (G : Network) (y : ℕ → ℝ) := slack F G.toEnds G.w y
def stride (s : Paint) (δ : ℝ) (i : ℕ) : ℝ :=
  (if Outer s i then δ else 0) - (if Inner s i then δ else 0)
def advance (F : Tree) (s : Paint) (y : ℕ → ℝ) (δ : ℝ) (i : ℕ) :=
  y i + slice F.R (stride s δ) i

structure Safe (F : Tree) (G : Network) (y : ℕ → ℝ) (s : Paint) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  expand : ∀ i ∈ F.R, i ∈ F.branch → Inner s i → δ ≤ y i
  grow : ∀ e ∈ G.E, ∀ i j, (upper F G.toEnds).joins i e j → Outer s i → Far s j →
    δ ≤ margin F G y e
  meet : ∀ e ∈ G.E, ∀ i j, (upper F G.toEnds).joins i e j → Outer s i → Outer s j → i ≠ j →
    2*δ ≤ margin F G y e

variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {F H : Tree} {G : Network} {K L : Cycles} {y y' : ℕ → ℝ} {δ τ : ℝ} {M : List ℕ}

@[simp] theorem board_r (F : Tree) (G : Network) (y : ℕ → ℝ) : (board F G y).R = F.R := rfl
@[simp] theorem board_g (F : Tree) (G : Network) (y : ℕ → ℝ) : (board F G y).g = upper F G.toEnds := rfl
@[simp] theorem mem_board : e ∈ (board F G y).E ↔ e ∈ G.E ∧ Tight F G.toEnds G.w y e := mem_filter
theorem board_sub (F : Tree) (G : Network) (y : ℕ → ℝ) : (board F G y).E ⊆ G.E := filter_subset .. 

theorem base_sound (h : Base F G K S T y) : Sound F G K y :=
  ⟨h.toDesign,h.dual,fun e he => h.tight e (h.recorded he)⟩

theorem Outer.up (h : Outer s i) (δ : ℝ) : stride s δ i = δ := by
  simp [stride,h,show ¬Inner s i from fun k => not_outer k h]

theorem Inner.down (h : Inner s i) (δ : ℝ) : stride s δ i = -δ := by
  simp [stride,h,not_outer h]

theorem Far.still (h : Far s i) (δ : ℝ) : stride s δ i = 0 := by
  obtain ⟨_,eq⟩ := far_iff.mp h
  simp [stride,Outer,Inner,eq,waitFor]

theorem modes (s : Paint) (i : ℕ) : Outer s i ∨ Inner s i ∨ Far s i := by
  rw [outer_iff,inner_iff,far_iff]
  rw [or_assoc]
  exact cases_label (s i)

theorem stride_add (s : Paint) (i : ℕ) (δ τ : ℝ) :
    stride s (δ+τ) i = stride s δ i + stride s τ i := by
  rcases modes s i with h|h|h
  · rw [h.up,h.up,h.up]
  · rw [h.down,h.down,h.down]; abel
  · rw [h.still,h.still,h.still,add_zero]

theorem advance_root (hi : i ∈ F.R) (y : ℕ → ℝ) (s : Paint) (δ : ℝ) :
    advance F s y δ i = y i + stride s δ i := by rw [advance,slice,if_pos hi]

theorem advance_below (hi : i ∉ F.R) (y : ℕ → ℝ) (s : Paint) (δ : ℝ) :
    advance F s y δ i = y i := by rw [advance,slice,if_neg hi,add_zero]

theorem advance_height (hi : i ∈ F.I) (y : ℕ → ℝ) (s : Paint) (δ : ℝ) :
    F.height (advance F s y δ) i = F.height y i + stride s δ (F.top i) := by
  unfold advance Tree.height; rw [sum_add_distrib]
  exact congrArg (_+·) (Tree.slice_root (stride s δ) hi)

theorem advance_edge (h : Design F G K) (he : e ∈ G.E)
    (j : (upper F G.toEnds).joins i e k) (ne : i ≠ k) (y : ℕ → ℝ) (s : Paint) (δ : ℝ) :
    charge F G.toEnds (advance F s y δ) e =
      charge F G.toEnds y e + (stride s δ i + stride s δ k) := by
  unfold advance
  rw [charge_add,Tree.charge_root _ (h.ends he).1 (h.ends he).2 (j.ne ne),j.eval]

theorem advance_inside (h : Design F G K) (he : e ∈ G.E) (a : ¬ External F G.toEnds e)
    (y : ℕ → ℝ) (s : Paint) (δ : ℝ) :
    charge F G.toEnds (advance F s y δ) e = charge F G.toEnds y e := by
  unfold advance
  rw [charge_add]
  have x : charge F G.toEnds (slice F.R (stride s δ)) e = 0 :=
    Tree.charge_vanish _ fun _ _ hc => if_neg fun hr =>
      a (Tree.cross_out hr (h.ends he).1 (h.ends he).2 hc)
  rw [x,add_zero]

theorem Sound.gap (h : Sound F G K y) (he : e ∈ G.E) : 0 ≤ margin F G y e :=
  sub_nonneg.mpr (h.dual.feasible e he)

end
end GM.Search

