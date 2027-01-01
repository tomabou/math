import GeneralMatching.Step.TotalCode

/-! 更新後の森と新しい記録の完成。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


def crop (n D : ℕ) (u : Stage) (s : Access) (w v : GM.Edges) (a : Answered)
    (q : Movement) : Crop :=
  let l := pruneList n q.2.2 u.1
  let p := parents n l
  let roots := rootIds n p l
  let outer := tops n p l
  let h := gaps n s.1 u.1 q.2.2 a.1.1
  let flow := incoming n s.2.1 a.1.2 q.1 a.2 v
  (l,compact n q.2.2 l,roots,report n s.2.1 (owners n u.1) h a.1.2 outer w,
    proposals n D s u.2.2.2.2.1 q.1 flow roots)

def updateData (n D : ℕ) (u : Stage) (s : Access) (w v : GM.Edges) (a : Answered) :=
  crop n D u s w v a (movement n s.1 u.1 a)

variable {s : Access} {a : Answered} {q : Movement} {v : GM.Edges} {x : ℕ → ℕ} {b : ℕ → Money}

theorem Play.crop_ok (h : Play F G K T N m c z D t b r x)
    (f : Current n G u F K T N m y t D) (st : Space n Q G)
    (wc : Catalog G.E (edgeValue G) w) (vc : Catalog (outsideSet F G) (edgeValue G) v)
    (tab : Tables n F N t s) (col : Painted n F G c z a.1)
    (mv : Moved n F z b r q)
    (read : ∀ e ∈ outsideSet F G,
      Twin.read a.2 (edgeRow G.toEnds (slack F G.toEnds c z) e) = (x e:ℝ))
    (first : (fun e => firstPrice (c e)) = G.w) :
    ReadyCrop n Q (crop n D u s w v a q) h.keep.prune G K
      (nextEdges F G c z b r) (fun i => firstPrice (updated F z b r i))
      (offers F G N D t x b) := by
  have orig := st.room f.space
  have space : h.keep.prune.I ⊆ range (2*G.V.card) := h.keep.small.trans f.space
  have small := st.room space
  have d := h.restrict h.keep
  have ord := h.pruned f.order mv
  have par := parents_ok ord d small
  have roots := rootIds_ok ord par small
  have outer := tops_ok ord par small
  have report' := h.record_ok f.complete f.order tab orig st.fit mv col outer wc
  have val := fun i hi => mv.incoming h.toDesign orig tab.top col vc read (i:=i) hi
  have counts := mv.proposals orig tab f.count val roots (h.keep.prune.roots.trans h.keep.small) D
  refine ⟨d,fun _ he => ((mem_record h.keep).mp he).1,
    fun _ he => ((mem_record h.keep).mp he).2.1,space,ord,
    compact_ok ord (mv.after.sub h.keep.small),roots,report',
    fun _ hi => counts.price hi,?_,?_,?_⟩
  · intro i hi
    have cap := h.offer_cap hi
    have mass : (F.tips i).card ≤ G.V.card := by
      rw [←h.leaves]; exact card_le_card inter_subset_right
    have := st.small
    omega
  · exact first ▸ h.final_dual.first
  · intro e he
    have τ := Tight.first (G:=G) (h.final_tight he)
    rw [first] at τ
    exact τ

theorem Play.update_ok (h : Play F G K T N m c z D t
    (inc (solution a.2)) (push F z (dec F (solution a.2))) x)
    (f : Current n G u F K T N m y t D) (st : Space n Q G)
    (wc : Catalog G.E (edgeValue G) w) (vc : Catalog (outsideSet F G) (edgeValue G) v)
    (tab : Tables n F N t s) (col : Painted n F G c z a.1)
    (read : ∀ e ∈ outsideSet F G,
      Twin.read a.2 (edgeRow G.toEnds (slack F G.toEnds c z) e) = (x e:ℝ))
    (first : (fun e => firstPrice (c e)) = G.w) :
    let b := inc (solution a.2)
    let r := push F z (dec F (solution a.2))
    ReadyCrop n Q (updateData n D u s w v a) h.keep.prune G K
      (nextEdges F G c z b r) (fun i => firstPrice (updated F z b r i))
      (offers F G N D t x b) :=
  h.crop_ok f st wc vc tab col
    (movement_ok h.toDesign f.order tab.parent (st.room f.space) a col.price) read first

end
end GM

