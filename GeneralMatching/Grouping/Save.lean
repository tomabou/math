import GeneralMatching.Grouping.Stage

/-! 記録と価格を保存し、印を決定する。期間の切替えでは印を零に戻す。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}


open WM WM.Machine

/-- 開いた後の森、第一価格、根、辺、一時的な印数。 -/
abbrev Crop := Listing × Values × List ℕ × Rows3 × Reals
abbrev Counts := ℕ × Reals

def resetMarks (n k d : ℕ) (a : Values) : Reals :=
  if decide (2*d ≤ k) then .empty else Trie.table n a

def account (p : Near.Plan) (n Q k D : ℕ) (w : Raw) : Counts :=
  let d := w.2.1.length - w.1.length
  (d,resetMarks n k d (Marks.select p (n,Q,D,w)))

def save (n : ℕ) (a : Crop) (M : List ℕ) (r : Listing) (x : Counts) : ℕ × Stage :=
  (x.1,r++a.1,Trie.table n a.2.1,bag n (numbered r),bag n (history a.1 a.2.2.2.1),x.2,M)

def collect (p : Near.Plan) (n Q k D : ℕ) (a : Crop) (z : Peel.Record) (r : Listing) :=
  save n a z.1.2 r (account p n Q k D
    (supply n z.1.1 r a.2.2.2.2 a.2.2.1 a.2.2.2.1))

def harvest (p : Near.Plan) (n Q k D V : ℕ) (a : Crop) (z : Peel.Record) :=
  collect p n Q k D a z (freeNames n (2*V) a.1 z.2)

structure Picked (n k D : ℕ) (m : Market) (u t : ℕ → ℕ) (x : Counts) : Prop where
  keep : Retained m D u t
  eq : x.1 = m.deficit
  price : MarksAt n x.2 (restart k m.deficit t)

variable {p : Near.Plan} {k Q D : ℕ} {l r : Listing} {a : Crop} {d t : ℕ → ℕ} {m : Market}
  {x : Counts} {w : Raw} {y : ℕ → ℝ}

/-- 明示的な開いた森の検査条件。未検査の辺列でも費用を評価できる。 -/
structure ReadyCrop (n Q : ℕ) (a : Crop) (F : Tree) (G : Network) (K : Cycles)
    (T : Nodes) (y : ℕ → ℝ) (d : ℕ → ℕ) : Prop where
  design : Design F G K
  sub : T ⊆ G.E
  ext : Loopless (upper F G.toEnds) T
  space : F.I ⊆ range (2*G.V.card)
  order : Ordered F K a.1
  price : Catalog F.I (fun i => (i,y i)) a.2.1
  roots : Catalog F.R id a.2.2.1
  edges : Catalog T (row (upper F G.toEnds)) a.2.2.2.1
  offers : ∀ i ∈ F.R, Trie.price n a.2.2.2.2 i = (d i:ℝ)
  small : ∀ i ∈ F.R, d i ≤ Q
  dual : Dual F G G.w y
  tight : ∀ e ∈ used F K T, Tight F G.toEnds G.w y e

theorem account_spec (input : Data m Q D d w) (good : Near.Good p n)
    (big : 4*Marks.size Q ≤ 2^n) (k : ℕ) : ∃ t, Picked n k D m d t (account p n Q k D w) := by
  obtain ⟨⟨t,h,c⟩,_⟩ := select_spec input good big
  have size : Q ≤ 2^n := by unfold Marks.size at big; omega
  have sm : Short n m.V := fun _ hi => (input.hv _ hi).trans_le size
  have eq : w.2.1.length - w.1.length = m.deficit := by
    rw [input.left.length,input.right.length]; rfl
  refine ⟨t,h,eq,?_⟩
  simp only [account,eq,resetMarks,decide_eq_true_eq,restart]
  split
  · intro i _
    simp [Trie.price,Trie.lookup]
  · exact c.marks sm h.outside

namespace ReadyCrop
variable (b : ReadyCrop n Q a F G K T y d) (s : Space n Q G)
  (h : Layout F (upper F G.toEnds) T N L n z A B H) (c : Catalog N (named L) r)
  (sn : N ⊆ range (2*G.V.card)) (old : ∀ i ∉ N, L i = K i)
include b s

theorem fit : Fit (upper F G.toEnds) n T := by
  have within : Within (upper F G.toEnds) F.R T := by
    intro e he
    obtain ⟨ha,hb⟩ := b.design.ends (b.sub he)
    exact ⟨Tree.index ha,Tree.index hb⟩
  exact ⟨b.ext,(s.room b.space).sub ((seen_sub within).trans F.roots),s.fit.sub b.sub⟩

include h c sn

theorem input (width : D ≤ Q) :
    Data h.market Q D d (supply n z.1.1 r a.2.2.2.2 a.2.2.1 a.2.2.2.1) :=
  h.data c ((s.room b.space).sub F.roots) b.roots b.edges b.offers
    (F.roots.trans (b.space.trans (range_mono s.small))) (sn.trans (range_mono s.small))
    (b.sub.trans s.edges) width b.small

include old in
theorem save_ok (f : Frame F G K T) (pick : Picked n k D h.market d t x)
    (signed : Marked F G h.market (Phase.width G.V.card (Phase.next k h.market.deficit))
      (restart k h.market.deficit t)) :
    Tracks n G (save n a z.1.2 r x).2 (Phase.next k (save n a z.1.2 r x).1)
      (save n a z.1.2 r x).1 (Phase.reset k (save n a z.1.2 r x).1 (∑ i ∈ h.market.V, t i)) := by
  have hv := (s.room b.space)
  have hp := (h.contract old).base f b.dual b.tight
  rw [← h.previous] at hp
  change Tracks n G _ (Phase.next k x.1) x.1 (Phase.reset k x.1 _)
  rw [pick.eq]
  refine ⟨_,_,_,_,_,_,_,⟨hp,h.complete f old,h.partition f,
    signed.grow (h.region.right.trans F.roots) _,h.space b.space sn,h.ordered b.order c old,?_,
    c.numbered.bag ((Short.range s.limit).sub sn),history_mask f b.order b.edges s.fit,
    pick.price,h.initial_pairs f⟩,rfl,restart_eq k h.market.deficit h.market t |>.symm⟩
  exact fun _ hi => b.price.prices hv _ (s.room (h.space b.space sn) _ hi)

end ReadyCrop
end
end GM

