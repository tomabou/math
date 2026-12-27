import GeneralMatching.Grouping.Names

/-! 根と記録辺を走査して印の輸送を準備する。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}


open WM
abbrev Rows3 := List Peel.Item
def directedA (n : ℕ) (a : Bits) (i : Peel.Item) : Bool :=
  if markedAt n a i.2.1 then !markedAt n a i.2.2 else markedAt n a i.2.2

def oriented (n : ℕ) (a : Bits) (p : Indices) (i : Peel.Item) : Marks.Item :=
  if markedAt n a i.2.1 then (i.1,i.2.1,locate n p i.2.2)
  else (i.1,i.2.2,locate n p i.2.1)
def give (n : ℕ) (p : Indices) (t : Reals) (i : ℕ) : Offer :=
  (i,locate n p i,Trie.price n t i)
def assemble (n : ℕ) (a : Bits) (p : Indices) (t : Reals) (v m : List ℕ) (w : Rows3) : Raw :=
  let b := v.filter (fun i => !markedAt n a i)
  (v.filter (markedAt n a), (b.filter (fun i => !existsAt n p i)) ++ m,
    b.map (give n p t), (w.filter (directedA n a)).map (oriented n a p))
def supply (n : ℕ) (a : Bits) (r : Listing) (t : Reals) (v : List ℕ) (w : Rows3) : Raw :=
  assemble n a (parents n r) t v (numbered r) w

namespace Layout
variable {v : List ℕ} {w : Rows3} {t : Reals} {r : Listing} {d : ℕ → ℕ} {Q D : ℕ}
  (h : Layout F g T N K n z A B H) (c : Catalog N (named K) r)
  (sm : Short n F.R)
include h sm

theorem flag (hi : i ∈ F.R) : markedAt n z.1.1 i ↔ i ∈ A :=
  h.split.chosen.note i (sm _ hi)

theorem forward (he : e ∈ T) : directedA n z.1.1 (row g e) ↔ e ∈ across g A T := by
  obtain ⟨ha,hb⟩ := h.within _ he
  simp only [directedA,row,across,mem_filter,he,true_and,h.flag sm ha]
  split <;> simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,h.flag sm hb] <;> tauto

include c

theorem direct (he : e ∈ across g A T) :
    oriented n z.1.1 (parents n r) (row g e) = h.market.link e := by
  obtain ⟨ha,hb⟩ := h.within _ (mem_filter.mp he).1
  simp only [oriented,row,h.flag sm ha,h.locate c sm ha,h.locate c sm hb,
    Market.link,market,GM.srcA,dstB,Function.comp_apply]
  split <;> rfl

theorem data (roots : Catalog F.R id v) (edges : Catalog T (row g) w)
    (price : ∀ i ∈ F.R, Trie.price n t i = (d i:ℝ))
    (fit : F.R ⊆ range Q) (sn : N ⊆ range Q) (se : T ⊆ range Q)
    (sd : D ≤ Q) (su : ∀ i ∈ F.R, d i ≤ Q) :
    Data h.market Q D d (supply n z.1.1 r t v w) := by
  have rest : Catalog (F.R \ A) id (v.filter fun i => !markedAt n z.1.1 i) :=
    roots.mask sdiff_subset (by
      intro i hi; simp [mem_sdiff,hi,Bool.eq_false_iff,h.flag sm hi])
  refine ⟨roots.mask h.left_root (fun _ hi => h.flag sm hi),?_,?_,?_,
    fun _ hi => mem_range.mp (fit (h.left_root hi)),?_,
    fun _ hi => mem_range.mp (fit (mem_sdiff.mp hi).1),
    fun _ hi => mem_range.mp (se (mem_filter.mp hi).1),
    sd,fun _ hi => su _ (mem_sdiff.mp hi).1⟩
  · have left : Catalog ((F.R \ A) \ seen g H) id
        ((v.filter fun i => !markedAt n z.1.1 i).filter fun i => !existsAt n (parents n r) i) :=
      rest.mask sdiff_subset (by
        intro i hi
        have hv := sm _ (mem_sdiff.mp hi).1
        simp [Bool.eq_false_iff,(h.collect c sm).has hv,hi])
    have eq : h.market.D = ((F.R \ A) \ seen g H) ∪ N := by
      change ((F.R \ seen g H) ∪ N) \ A = _
      ext i
      have : i ∈ N → i ∉ A := fun hi => (mem_sdiff.mp (h.market_fresh hi)).2
      simp only [mem_union,mem_sdiff]
      tauto
    rw [eq]
    exact left.append c.numbered (Disjoint.mono_left (sdiff_subset.trans sdiff_subset) h.sep.symm)
  · apply rest.map_eq (f:=give n (parents n r) t)
    intro i hi
    have hv := (mem_sdiff.mp hi).1
    rw [give,id_eq,h.locate c sm hv,price _ hv]; rfl
  · exact (edges.mask (U:=across g A T) (p:=directedA n z.1.1) (filter_subset _ _)
      (fun _ he => h.forward sm he)).map_eq (f:=oriented n z.1.1 (parents n r)) (fun _ he => h.direct c sm he)
  · intro i hi
    rcases mem_union.mp (mem_sdiff.mp hi).1 with ho|hn
    · exact mem_range.mp (fit (mem_sdiff.mp ho).1)
    · exact mem_range.mp (sn hn)

end Layout
end
end GM

