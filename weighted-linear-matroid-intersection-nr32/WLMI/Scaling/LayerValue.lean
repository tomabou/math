import WLMI.Scaling.LayerAdjust
import WLMI.Distances.Refresh

/-! # Column prices and priority compression after a distance shift -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {w : Wt n} {x' y' : Wt r} {δ : ℝ}

def reprice [DecidableEq K] (A : Tab K r n) (x' : Wt r) (p : Wt n) (e : Fin n) : ℝ :=
  (List.finRange r).foldr (fun i t => if A i e = 0 then t else min (x' i) t) (p e)

section
variable [DecidableEq K] {A : Tab K r n}

theorem reprice_le (A : Tab K r n) (x' : Wt r) (p : Wt n) (e : Fin n) :
    reprice A x' p e ≤ p e ∧ ∀ i, A i e ≠ 0 → reprice A x' p e ≤ x' i := by
  let f := fun (i : Fin r) (t : ℝ) => if A i e = 0 then t else min (x' i) t
  have h (s : List (Fin r)) : s.foldr f (p e) ≤ p e ∧
      ∀ i ∈ s, A i e ≠ 0 → s.foldr f (p e) ≤ x' i := by
    induction s with
    | nil => simp
    | cons i s ih =>
      have hu : f i (s.foldr f (p e)) ≤ s.foldr f (p e) := by
        unfold f; split <;> simp
      refine ⟨hu.trans ih.1,?_⟩
      intro j hj hn
      rcases List.mem_cons.mp hj with rfl|hg
      · simp [f,hn]
      · exact hu.trans (ih.2 _ hg hn)
  exact ⟨(h _).1,fun i => (h _).2 i (by simp)⟩

theorem le_reprice {z : ℝ} (hp : z ≤ p e) (ha : ∀ i, A i e ≠ 0 → z ≤ x' i) :
    z ≤ reprice A x' p e := by
  unfold reprice
  generalize List.finRange r = s
  induction s with
  | nil => exact hp
  | cons i s ih =>
    rw [List.foldr_cons]
    split
    · exact ih
    · exact le_min (ha i ‹_›) ih

theorem reprice_grid (hx : Grid x') (hp : Grid p) (A : Tab K r n) : Grid (reprice A x' p) := by
  intro e
  unfold reprice
  generalize List.finRange r = s
  induction s with
  | nil => exact hp e
  | cons i s ih =>
    rw [List.foldr_cons]
    split
    · exact ih
    · rcases le_total (x' i) _ with h|h
      · rw [min_eq_left h]; exact hx _
      · rw [min_eq_right h]; exact ih

def dualR (w p : Wt n) (e : Fin n) := w e - p e - 1

theorem price_right (h : Good S x y a b c p q T)
    (g : Raised S (weight p q) x y x' y' δ) (he : S.2.1 j e ≠ 0) :
    dualR (weight p q) (reprice S.1.1 x' p) e ≤ y' j := by
  unfold dualR
  have hh : weight p q e - y' j - 1 ≤ reprice S.1.1 x' p e := by
    apply le_reprice
    · unfold weight; linarith [h.r he,(g.shift.b j).1]
    · intro i hi; linarith [g.feasible.bound (i := i) (j := j) (e := e) ⟨hi,he⟩]
  linarith

theorem price_pair (v : Valid D F S) (h : Good S x y a b c p q T)
    (g : Raised S (weight p q) x y x' y' δ) (hb : Matched S i j e) :
    x' i = reprice S.1.1 x' p e ∧ y' j = dualR (weight p q) (reprice S.1.1 x' p) e + 1 := by
  have hz : S.1.1 i e ≠ 0 := by simp [v.ba _ _ hb.1]
  have he : x' i = reprice S.1.1 x' p e := by
    refine le_antisymm (le_reprice ((g.shift.a i).2.trans_eq (h.pair hb).1) ?_)
      ((reprice_le _ _ _ _).2 i hz)
    intro u hu
    by_cases hui : u = i
    · exact hui.symm ▸ le_rfl
    · exact (hu (by simp [v.ba _ _ hb.1,hui])).elim
  exact ⟨he,by unfold dualR; linarith [g.feasible.tight hb]⟩

end

/-- Only the r B rows are needed to rank all the vertices. Half ranks
between two consecutive rows distinguish column labels from sources. -/
abbrev Priority := Lex (ℝ × ℕ)

def ordered (s : ℝ) (i : ℕ) : Priority := toLex (s,i)

def preceding (V : Fin r → Priority) (k : Priority) : ℕ :=
  #(univ.filter fun j => V j < k)

theorem preceding_le (V : Fin r → Priority) (k : Priority) : preceding V k ≤ r :=
  (card_le_univ _).trans (by simp)

theorem preceding_mono {V : Fin r → Priority} {s t : Priority} (h : s ≤ t) :
    preceding V s ≤ preceding V t :=
  card_le_card fun _ hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2.trans_le h⟩

theorem preceding_lt {V : Fin r → Priority} {t : Priority} (h : V j < t) :
    preceding V (V j) < preceding V t := by
  apply card_lt_card
  refine ⟨fun u hu => mem_filter.mpr ⟨mem_univ u,(mem_filter.mp hu).2.trans h⟩,?_⟩
  intro hs
  exact lt_irrefl _ (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ j,h⟩))).2

def top (r n : ℕ) := floor r n + 2*r + 2

def rowHeight (n : ℕ) (V : Fin r → Priority) (s : Priority) : ℕ :=
  floor r n + 2*preceding V s + 1

def colHeight (l : Lab r n) (V : Fin r → Priority) (e : Fin n) (s : Priority) : ℕ :=
  if locate l e = none then floor r n + 2*preceding V s else 0

theorem colHeight_cap (l : Lab r n) (V : Fin r → Priority) (e : Fin n) (s : Priority) :
    colHeight l V e s < top r n := by
  have := preceding_le V s
  unfold colHeight top
  split <;> omega

theorem col_lt_row (l : Lab r n) (V : Fin r → Priority) (e : Fin n)
    {s t : Priority} (h : s < t) : colHeight l V e s < rowHeight n V t := by
  have := preceding_mono (V := V) h.le
  unfold colHeight rowHeight
  split <;> omega

theorem row_lt_col (l : Lab r n) (V : Fin r → Priority) (e : Fin n)
    {s : Priority} (h : V j < s) (hg : locate l e = none) :
    rowHeight n V (V j) < colHeight l V e s := by
  have := preceding_lt h
  unfold colHeight rowHeight
  rw [ite_eq_left hg]; omega

end WLMI.Layer
end

/-! # Reconstructing an ordered instance after a price update -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {w : Wt n} {x' y' : Wt r} {δ : ℝ}

theorem locate_mem {l : Lab r n} (h : locate l e = some i) : l i = some e := by
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨j,hj⟩ := scan_mem hu
  split at hj
  · cases hj; assumption
  · contradiction

def newKey {m : ℕ} (x x' : Wt m) (h : Height m) (i : Fin m) :=
  ordered (x i - x' i) (h i)

def newRow (n : ℕ) (V : Fin r → Priority) (U : Fin r → Priority) : Height r :=
  fun i => rowHeight n V (U i)

def newCol (l : Lab r n) (V : Fin r → Priority) (W : Fin n → Priority) : Height n :=
  fun e => colHeight l V e (W e)

def restart (S : Pair K r n) (x y : Wt r) (a b : Height r) (c : Height n)
    (p : Wt n) (x' y' : Wt r) (p' : Wt n) : Frame K r n :=
  let V := newKey y' y b
  (S,(x',y'),newRow n V (newKey x x' a),newRow n V V,newCol S.2.2 V (newKey p p' c))

theorem newRow_active (V U : Fin r → Priority) (i : Fin r) :
    floor r n ≤ newRow n V U i := by unfold newRow rowHeight; omega

omit [Field K] in
theorem restart_band (S : Pair K r n) (V U : Fin r → Priority) (W : Fin n → Priority) :
    Band S (newRow n V U) (newRow n V V) (newCol S.2.2 V W) 1 (floor r n) := by
  refine ⟨fun i => .inr (newRow_active _ _ _),fun i => .inr (newRow_active _ _ _),
    ?_,fun _ _ => newRow_active _ _ _⟩
  intro g
  unfold newCol colHeight
  split <;> omega

variable [DecidableEq K]

theorem left_order (h : Good S x y a b c p q T)
    (g : Left S x' (reprice S.1.1 x' p) i e) :
    newKey p (reprice S.1.1 x' p) c e < newKey x x' a i := by
  apply Prod.Lex.lt_iff.mpr
  rcases (h.l g.1).lt_or_eq with he|he
  · left
    change p e - reprice S.1.1 x' p e < x i - x' i
    linarith [g.2]
  · right
    exact ⟨by simp only [newKey,ordered,ofLex_toLex,he,g.2],h.lt ⟨g.1,he.symm⟩⟩

theorem right_order (h : Good S x y a b c p q T)
    (g : Right S y' (dualR (weight p q) (reprice S.1.1 x' p)) j e) :
    newKey y' y b j < newKey p (reprice S.1.1 x' p) c e := by
  have hz := g.2
  unfold dualR weight at hz
  apply Prod.Lex.lt_iff.mpr
  rcases (h.r g.1).lt_or_eq with he|he
  · left
    change y' j - y j < p e - reprice S.1.1 x' p e
    linarith
  · right
    exact ⟨by simp only [newKey,ordered,ofLex_toLex]; linarith,h.rt ⟨g.1,he.symm⟩⟩

theorem restart_ok (v : Valid D F S) (h : Good S x y a b c p q T)
    (g : Raised S (weight p q) x y x' y' δ) :
    let p' := reprice S.1.1 x' p
    Start D F p' (dualR (weight p q) p') (top r n) (restart S x y a b c p x' y' p') := by
  let p' := reprice S.1.1 x' p
  let q' := dualR (weight p q) p'
  let V := newKey y' y b
  let U := newKey x x' a
  let W := newKey p p' c
  refine ⟨v,?_,restart_band _ _ _ _,by unfold top; omega⟩
  change Good S x' y' (newRow n V U) (newRow n V V) (newCol S.2.2 V W) p' q' (top r n)
  constructor
  · intro i e hi
    exact (reprice_le _ _ _ _).2 i hi
  · exact fun he => price_right h g he
  · intro i e hi
    exact col_lt_row _ _ _ (left_order h hi)
  · intro j e hj
    apply row_lt_col S.2.2 V e (right_order h hj)
    cases hl : locate S.2.2 e with
    | none => rfl
    | some k =>
      have hk := locate_mem hl
      obtain ⟨i,hi⟩ := v.back hk
      have hne : j = k := by
        by_contra hn; exact hj.1 (by simp [v.bb _ _ hk,hn])
      subst k
      have he := (price_pair v h g (i := i) (j := j) (e := e) ⟨hi,hk⟩).2
      change y' j = q' e + 1 at he
      linarith [hj.2]
  · intro i; unfold newRow rowHeight; omega
  · exact fun _ => colHeight_cap _ _ _ _
  · intro i j e hm
    obtain ⟨hl,hr⟩ := price_pair v h g hm
    have he : U i = V j := by
      dsimp only [U,V,newKey]
      rw [(h.pair hm).2.2.1,show x i - x' i = y' j - y j by linarith [g.shift.eq hm]]
    exact ⟨hl,hr,by simp [newRow,he],by simp [newCol,colHeight,locate_ok v.bb hm.2]⟩

theorem dualR_weight (w p : Wt n) : weight p (dualR w p) = w := by
  funext i; unfold weight dualR; ring

end WLMI.Layer
end

/-! # The price estimate controlling one digit -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset Fast Gauss

variable {A : Tab K r n} {s : Finset (Fin n)} {l : Lab r n} {w : Wt n}

theorem permutation {M : Sq K r} (h : M.det ≠ 0) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, M (σ i) i ≠ 0 := by
  rw [Matrix.det_apply'] at h
  obtain ⟨σ,_,hs⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨σ,fun i => prod_ne_zero_iff.mp (right_ne_zero_of_mul hs) i (mem_univ _)⟩

/-- Unmatched slots keep their initial unit columns. -/
theorem net_upper {s : Side K r n} {P : Fin r → Prop}
    (h : Net A s P) (hb : Basic s.1 s.2)
    (ha : ∀ i e, A i e ≠ 0 → p e ≤ x i) :
    wt p (picked s.2) + ∑ i, (if s.2 i = none then x i else 0) ≤ score x := by
  obtain ⟨M,hM,_⟩ := h.left_inv hb
  obtain ⟨σ,hs⟩ := permutation (Matrix.det_ne_zero_of_left_inverse hM)
  unfold wt score
  rw [← hb.total,total,sumRange_eq,← sum_add_distrib,← Equiv.sum_comp σ x]
  apply sum_le_sum
  intro i _
  have hi := hs i
  cases he : s.2 i with
  | none =>
    have hh : σ i = i := by
      by_contra hn
      simp [dress,he,hn] at hi
    simp [hh]
  | some f =>
    have hh : A (σ i) f ≠ 0 := by simpa [dress,he] using hi
    simpa using ha _ _ hh

theorem count_free (h : Basic A l) :
    #(univ.filter fun i => l i = none) = r - (picked l).card := by
  have he := h.total (fun _ => (1 : ℕ))
  rw [total,sumRange_eq,sum_const,smul_eq_mul,mul_one] at he
  have h' : #(univ.filter fun i => l i = none) + (picked l).card = r := by
    have hm : #(univ.filter fun i => l i = none) =
        ∑ i, if l i = none then (1 : ℕ) else 0 := by simp
    rw [← he,hm,← sum_add_distrib]
    calc
      _ = ∑ _i : Fin r, (1:ℕ) := by
        apply sum_congr rfl
        intro i _
        cases l i <;> simp
      _ = _ := by simp
  omega

theorem balanced (hv : Valid D F S) (h : Feasible S w x y) :
    value x y = wt w (picked S.1.2) + (∑ i, if S.1.2 i = none then x i else 0) +
      ∑ j, if S.2.2 j = none then y j else 0 := by
  let a : Wt n := fun f => ((locate S.1.2 f).map x).getD 0
  let b : Wt n := fun f => ((locate S.2.2 f).map y).getD 0
  have hw : wt w (picked S.1.2) = total S.1.2 a + total S.2.2 b := by
    unfold wt
    rw [hv.ba.total,hv.bb.total,← hv.same,← sum_add_distrib]
    apply sum_congr rfl
    intro e he
    obtain ⟨i,hi⟩ := mem_picked.mp he
    obtain ⟨j,hj⟩ := hv.mate hi
    simpa [a,b,locate_ok hv.ba hi,locate_ok hv.bb hj] using
      h.tight (i := i) (j := j) (e := e) ⟨hi,hj⟩
  have row (s : Side K r n) (z : Wt r) (hs : Basic s.1 s.2) :
      score z = total s.2 (fun f => ((locate s.2 f).map z).getD 0) +
        ∑ i, if s.2 i = none then z i else 0 := by
    rw [score,total,sumRange_eq,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases hi : s.2 i with
    | none => simp
    | some e => simp [locate_ok hs hi]
  rw [value,row S.1 x hv.ba,row S.2 y hv.bb,hw]
  unfold a b; ring

theorem full_bound (ha : Indep A s) (hs : s.card = r)
    (hc : ∀ i e, A i e ≠ 0 → p e ≤ x i) :
    wt p s ≤ score x := by
  obtain ⟨f,hf,hg⟩ := ha.support
  let σ : s ≃ Fin r := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf,by simp [hs]⟩)
  rw [score,← σ.sum_comp,wt,← sum_attach s p,← univ_eq_attach]
  exact sum_le_sum (fun e _ => hc _ _ (hg e))

theorem lower (h : Good S x y a b c p q T) (hv : Valid D F S) (hc : Common D F s)
    (hs : s.card = r) :
    wt (weight p q) s - (s \ picked S.1.2).card ≤ value x y := by
  have hh := hv.transport hc
  let t : Wt n := fun e => if e ∈ picked S.1.2 then q e + 1 else q e
  have ht : ∀ j e, S.2.1 j e ≠ 0 → t e ≤ y j := by
    intro j e he
    by_cases hp : e ∈ picked S.1.2
    · obtain ⟨i,hi⟩ := mem_picked.mp hp
      obtain ⟨v,hj⟩ := hv.mate hi
      have hvj : j = v := by by_contra hn; exact he (by simp [hv.bb _ _ hj,hn])
      subst v
      simp [-mem_picked,t,hp,(h.pair (i := i) (j := j) (e := e) ⟨hi,hj⟩).2.1]
    · simpa [-mem_picked,t,hp] using h.r he
  have ha := full_bound (p := p) (x := x) hh.1 hs (fun _ _ hg => h.l hg)
  have hb := full_bound hh.2 hs ht
  have he : wt (weight p q) s = wt p s + wt t s + ((s \ picked S.1.2).card:ℝ) := by
    have hset : s \ picked S.1.2 = s.filter (fun i => i ∉ picked S.1.2) := by ext; simp
    rw [hset,← sum_boole]
    unfold wt
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ picked S.1.2 <;> simp [-mem_picked,weight,t,hi,add_assoc]
  rw [he,add_sub_cancel_right]
  exact add_le_add ha hb

end WLMI.Layer
end

/-!
# Upper price envelope

The input to a digit is normalized once. The Net witnesses follow
the unused columns of that normalization until they are consumed.
-/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Fast Finset

variable {A B : Tab K r n} {w z : Wt n} {x₀ y₀ x' y' : Wt r} {δ μ : ℝ} {S' : Pair K r n}
  {m : ℕ}

structure Anchor (A B : Tab K r n) (x₀ y₀ : Wt r) (S : Pair K r n) (x y : Wt r) (δ : ℝ) :
    Prop where
  left : Net A S.1 (fun i => x i = x₀ i - δ)
  right : Net B S.2 (fun i => y i = y₀ i)

structure Majorant (A B : Tab K r n) (w : Wt n) (x₀ y₀ : Wt r) (z : Wt n) : Prop where
  left : ∀ i e, A i e ≠ 0 → z e ≤ x₀ i
  right : ∀ j e, B j e ≠ 0 → w e - z e ≤ y₀ j

theorem Anchor.main (h : Anchor A B x₀ y₀ S x y δ)
    (hp : Majorant A B w x₀ y₀ z) (hv : Valid D F S) (hf : Feasible S w x y) :
    value x y ≤ value x₀ y₀ - defect S * δ := by
  have h₁ := net_upper h.left hv.ba hp.left
  have h₂ := net_upper h.right hv.bb hp.right
  have h₃ : (∑ i, if S.1.2 i = none then x₀ i else 0) =
      (∑ i, if S.1.2 i = none then x i else 0) + (defect S:ℝ)*δ := by
    have hc : (∑ i, if S.1.2 i = none then δ else 0) = (defect S:ℝ)*δ := by
      rw [← sum_filter,sum_const,count_free hv.ba,nsmul_eq_mul,defect]
    rw [← hc,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases he : S.1.2 i = none
    · simp only [he,ite_true]
      obtain ⟨_,_,hh⟩ := h.left
      linarith [(hh i he).1]
    · simp [he]
  have h₄ : (∑ i, if S.2.2 i = none then y₀ i else 0) =
      ∑ i, if S.2.2 i = none then y i else 0 := by
    obtain ⟨_,_,hh⟩ := h.right
    apply sum_congr rfl
    intro i _
    by_cases he : S.2.2 i = none
    · simp [he,(hh i he).1]
    · simp [he]
  rw [h₃] at h₁
  rw [h₄,← hv.same,wt,sum_sub_distrib] at h₂
  rw [balanced hv hf]
  unfold wt at *
  unfold value
  linarith

theorem anchored (S : Pair K r n) (x y : Wt r) :
    Anchor S.1.1 S.2.1 x y S x y 0 :=
  ⟨net_self (fun _ _ => by simp),net_self (fun _ _ => rfl)⟩

theorem Anchor.next (h : Anchor A B x₀ y₀ S x y δ)
    (hs : Shift S x y x' y' μ) {y'' : Wt r} (ht : Transfer S y' S' y'' m) :
    Anchor A B x₀ y₀ S' x' y'' (δ+μ) := by
  refine ⟨net_trans h.left ht.left (fun _ ha => ha) ?_,
    net_trans h.right ht.right (fun _ ha => ha.1) ?_⟩
  · intro i hi hj
    rw [hs.src i hj,hi]; ring
  · intro j hj hh
    exact hh.2.trans ((hs.dst j hh.1).trans hj)

theorem full_eq {s : Finset (Fin n)} (hv : Valid D F S) (hf : Feasible S w x y)
    (hs : s = picked S.1.2) (h : defect S = 0) : value x y = wt w s := by
  have h₁ : #(univ.filter fun i => S.1.2 i = none) = 0 := (count_free hv.ba).trans h
  have h₂ : #(univ.filter fun i => S.2.2 i = none) = 0 := by
    rw [count_free hv.bb,← hv.same]; exact h
  rw [hs,balanced hv hf,← sum_filter,← sum_filter,card_eq_zero.mp h₁,card_eq_zero.mp h₂]
  simp

theorem full_approx (hv : Valid D F S) (hf : Good S x y a b c p q T) (h : defect S = 0) :
    Basis D F (picked S.1.2) ∧ ∀ s, Basis D F s →
      wt (weight p q) s ≤ wt (weight p q) (picked S.1.2) + (s \ picked S.1.2).card := by
  have hc := hv.common.1.card_le
  unfold defect at h
  refine ⟨basis_iff.mpr ⟨hv.common,by omega⟩,?_⟩
  intro s hs
  obtain ⟨ha,hb⟩ := basis_iff.mp hs
  exact sub_le_iff_le_add.mp ((lower hf hv ha hb).trans_eq (full_eq hv hf.feasible rfl h))

end WLMI.Layer
end
