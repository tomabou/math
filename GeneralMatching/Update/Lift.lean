import GeneralMatching.Update.Optimal

/-! 一試行だけの二成分の費用と価格。スラックでの第二成分は未記録辺の乱数だけ。 -/
namespace GM
open Finset
noncomputable section

def tint (A : Nodes) (y r : ℕ → ℝ) (i : ℕ) : Money := toLex (y i,slice A r i)

def dyedCost (F : Tree) (G : Network) (R A : Nodes) (n : ℕ) (r : ℕ → ℝ) (e : ℕ) : Money :=
  toLex (G.w e,extraCost n R r e + charge F G.toEnds (slice A r) e)

structure Base (F : Tree) (G : Network) (K : Cycles) (R A : Nodes) (y : ℕ → ℝ) : Prop
    extends Prepared F G K R A where
  dual : Dual F G G.w y
  tight : ∀ e ∈ R, Tight F G.toEnds G.w y e
  fresh : ∀ i ∈ F.branch, i ∉ A → i ∈ F.R ∧ y i = 0

structure Start (F : Tree) (G : Network) (K : Cycles) (R : Nodes) (c y : ℕ → Money) : Prop
    extends Design F G K where
  dual : Dual F G c y
  exactR : ∀ e ∈ G.E, Tight F G.toEnds c y e ↔ e ∈ R
  recorded : links F K ⊆ R
  inner : ∀ i ∈ F.branch, i ∉ F.R → 0 < y i

variable {F : Tree} {G : Network} {K H : Cycles} {R A T : Nodes} {y r : ℕ → ℝ}
  {n i j e : ℕ} {Q : Graph}

theorem price_charge (f : Money →+ ℝ) (F : Tree) (g : Ends) (p : ℕ → Money) (e : ℕ) :
    f (charge F g p e) = charge F g (fun i => f (p i)) e := by
  rw [charge,map_sum,charge]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem first_le {a b : Money} (h : a ≤ b) : firstPrice a ≤ firstPrice b :=
  (Prod.Lex.le_iff.mp h).elim (fun t => t.le) (fun t => t.1.le)

theorem Dual.first {c p : ℕ → Money} (h : Dual F G c p) :
    Dual F G (fun e => firstPrice (c e)) (fun i => firstPrice (p i)) := by
  refine ⟨h.vertices,h.odd,fun _ hi => first_le (h.sign _ hi),fun e he => ?_⟩
  rw [←price_charge]
  exact first_le (h.feasible _ he)

theorem Tight.first {c p : ℕ → Money} (h : Tight F G.toEnds c p e) :
    Tight F G.toEnds (fun i => firstPrice (c i)) (fun i => firstPrice (p i)) e := by
  rw [Tight,←price_charge,h]

theorem tint_charge (F : Tree) (g : Ends) (A : Nodes) (y r : ℕ → ℝ) (e : ℕ) :
    charge F g (tint A y r) e = toLex (charge F g y e,charge F g (slice A r) e) := by
  apply money_eq <;> rw [price_charge] <;> rfl

theorem dyed_slack (F : Tree) (G : Network) (R A : Nodes) (y r : ℕ → ℝ) (n e : ℕ) :
    slack F G.toEnds (dyedCost F G R A n r) (tint A y r) e =
      toLex (slack F G.toEnds G.w y e,extraCost n R r e) := by
  rw [slack,dyedCost,tint_charge,←toLex_sub]
  congr 1
  ext <;> simp [slack]

theorem Contract.base {P : F.Fold} (h : Contract G K T P H) (f : Frame F G K T)
    (d : Dual F G G.w y) (t : ∀ e ∈ used F K T, Tight F G.toEnds G.w y e) :
    Base P.grow G H (used F K T) F.branch (slice F.I y) := by
  have prep := h.prepare f
  refine ⟨prep,⟨prep.leaves,prep.odd,?_,?_⟩,?_,?_⟩
  · intro i hi
    rw [P.branch] at hi
    rcases mem_union.mp hi with a|b
    · rw [slice,if_pos (F.branch_sub a)]; exact d.sign i a
    · rw [slice,if_neg (mem_sdiff.mp b).2]
  · intro e he; rw [P.charge]; exact d.feasible _ he
  · intro e he; rw [Tight,P.charge]; exact t _ he
  · intro i hi hn
    rw [P.branch] at hi
    have hv := mem_sdiff.mp ((mem_union.mp hi).resolve_left hn)
    exact ⟨hv.1,if_neg hv.2⟩

theorem Base.start (h : Base F G K R A y)
    (pos : ∀ i ∈ A, 0 < r i) (noise : ∀ e ∈ G.E, 0 < r (2*n+e)) :
    Start F G K R (dyedCost F G R A n r) (tint A y r) := by
  have nn (i) : 0 ≤ slice A r i := by
    unfold slice; split
    · exact (pos _ ‹_›).le
    · exact le_rfl
  have le (e) (he : e ∈ G.E) : 0 ≤ extraCost n R r e := by
    unfold extraCost; split
    · exact le_rfl
    · exact (noise _ he).le
  refine ⟨h.toDesign,⟨h.leaves,h.odd,?_,?_⟩,?_,h.recorded,?_⟩
  · intro i hi
    exact Prod.Lex.le_iff.mpr ((h.dual.sign _ hi).lt_or_eq.imp_right fun a => ⟨a,nn i⟩)
  · intro e he
    rw [tint_charge,dyedCost]
    exact Prod.Lex.le_iff.mpr ((h.dual.feasible _ he).lt_or_eq.imp_right
      fun a => ⟨a,le_add_of_nonneg_left (le e he)⟩)
  · intro e he
    rw [Tight,tint_charge,dyedCost,toLex.injective.eq_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨_,k⟩
      by_contra hn
      rw [extraCost,if_neg hn] at k
      exact (lt_add_of_pos_left _ (noise _ he)).ne k
    · intro t
      exact ⟨h.tight _ t,by rw [extraCost,if_pos t,zero_add]⟩
  · intro i hi hn
    have ha : i ∈ A := by_contra fun t => hn (h.fresh _ hi t).1
    rw [tint,slice,if_pos ha]
    exact Prod.Lex.lt_iff.mpr ((h.dual.sign _ hi).lt_or_eq.imp_right fun a => ⟨a,pos _ ha⟩)

theorem Base.draw (h : Base F G K R A y) (hA : ∀ i ∈ A, i < 2*Q.n) (hE : ∀ e ∈ G.E, e < Q.m)
    (x : Coins.Draw Q) : Start F G K R
      (dyedCost F G R A Q.n (Coins.sample x)) (tint A y (Coins.sample x)) :=
  h.start (fun _ hi => Coins.sample_pos _ ((hA _ hi).trans_le (Nat.le_add_right ..)))
    (fun _ he => Coins.sample_pos _ (Nat.add_lt_add_left (hE _ he) _))

end
end GM
