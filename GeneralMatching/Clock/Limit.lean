import GeneralMatching.Clock.Advance

/-! 未被覆の根があるとき、有限の時刻に少なくとも一つ制約に当たる。 -/
namespace GM.Search
open Finset
noncomputable section
variable {B B' : Board} {s t : Paint} {i j k a b e f g u v x z d n : ℕ} {S T : Nodes}
variable {F H : Tree} {G : Network} {K L : Cycles} {y y' : ℕ → ℝ} {δ τ : ℝ} {M : List ℕ}


theorem Scene.change (h : Scene F G K y s d) (δ : ℝ) :
    (∑ i ∈ F.I, Search.advance F s y δ i) = (∑ i ∈ F.I, y i) + d * δ := by
  have eq : (F.R.filter (Outer s)).card = (F.R.filter (Inner s)).card + d := h.legal.balance
  simp only [Search.advance,sum_add_distrib,slice]
  rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr F.roots]
  unfold stride
  rw [sum_sub_distrib,←sum_filter,←sum_filter,sum_const,sum_const,eq]
  simp only [nsmul_eq_mul,Nat.cast_add]
  ring

theorem Scene.bounded (h : Scene F G K y s d) (p : Spans G M) (a : Safe F G y s δ) :
    (∑ i ∈ F.I, y i) + d * δ ≤ PriceOf G M := by
  rw [←h.change]; exact (h.advance a).dual.weak p

/-- A candidate is specified by its waiting time measured from the current state. -/
inductive Limit (F : Tree) (G : Network) (y : ℕ → ℝ) (s : Paint) : ℝ → Prop
| expand {i} : i ∈ F.R → i ∈ F.branch → Inner s i → Limit F G y s (y i)
| grow {e i j} : e ∈ G.E → (upper F G.toEnds).joins i e j → Outer s i → Far s j →
    Limit F G y s (margin F G y e)
| meet {e i j} : e ∈ G.E → (upper F G.toEnds).joins i e j → Outer s i → Outer s j → i ≠ j →
    Limit F G y s (margin F G y e / 2)

theorem Limit.nonneg (a : Limit F G y s δ) (h : Sound F G K y) : 0 ≤ δ := by
  cases a with
  | expand _ hi => exact h.dual.sign _ hi
  | grow he => exact h.gap he
  | meet he => exact div_nonneg (h.gap he) (by norm_num)

theorem safe (pos : 0 ≤ δ) (min : ∀ τ, Limit F G y s τ → δ ≤ τ) : Safe F G y s δ := by
  refine ⟨pos,fun i hi hb ho => min _ (.expand hi hb ho),
    fun _ he _ _ w x z => min _ (.grow he w x z),?_⟩
  intro e he i j w a b ne
  linarith only [min _ (.meet he w a b ne)]

theorem Scene.exists_limit (h : Scene F G K y s d) (p : Spans G M) (pos : 0 < d) :
    ∃ δ, Limit F G y s δ := by
  by_contra no
  let a := PriceOf G M - ∑ i ∈ F.I, y i
  have le : 0 ≤ a := sub_nonneg.mpr (h.dual.weak p)
  have w := h.bounded p (safe (s:=s) (δ:=a+1) (by linarith) (fun τ e => (no ⟨τ,e⟩).elim))
  have eq : 1 ≤ (d:ℝ) := by exact_mod_cast pos
  have f := mul_le_mul_of_nonneg_right eq (show 0 ≤ a+1 by linarith)
  unfold a at *
  linarith

theorem grow_arc (h : Design F G K) (he : e ∈ G.E) (w : (upper F G.toEnds).joins i e j)
    (a : Outer s i) (b : Far s j) (eq : δ = margin F G y e) :
    Arc (board F G (Search.advance F s y δ)) i e j :=
  make_arc h he w (a.ne_far b) (by rw [a.up,b.still,add_zero,eq])

theorem meet_arc (h : Design F G K) (he : e ∈ G.E) (w : (upper F G.toEnds).joins i e j)
    (a : Outer s i) (b : Outer s j) (ne : i ≠ j) (eq : δ = margin F G y e / 2) :
    Arc (board F G (Search.advance F s y δ)) i e j :=
  make_arc h he w ne (by rw [a.up,b.up]; linarith)

theorem open_zero (hi : i ∈ F.R) (o : Inner s i) (eq : δ = y i) :
    Search.advance F s y δ i = 0 := by rw [advance_root hi,o.down,eq,add_neg_cancel]

end
end GM.Search

