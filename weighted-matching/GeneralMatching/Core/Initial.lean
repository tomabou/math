import GeneralMatching.Core.Index

/-! 初期状態。頂点だけの森、空のマッチング、印なし。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


def solo (S : Nodes) : Market where
  A := ∅
  D := S
  V := S
  E := ∅
  a := id
  b := id
  c := id
  links := by simp
  belongs := fun _ hi => hi
  feasible := ⟨id,by simp,by simp,Set.injOn_id _⟩

def initialPrice (w : GM.Edges) : ℝ :=
  w.foldr (fun e v => if decide (wt e ≤ v) then wt e else v) 0

def startState (n V : ℕ) (w : GM.Edges) : Stage :=
  let v := List.range V
  let m := initialPrice w
  (v.map (fun i => (i,[])),build n v (fun i => (i,m)),.empty,.empty,.empty,[])

theorem initial_bound (w : GM.Edges) :
    initialPrice w ≤ 0 ∧ ∀ e ∈ w, initialPrice w ≤ wt e := by
  induction w with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons a w ih =>
    have eq : initialPrice (a::w) = min (wt a) (initialPrice w) := by
      simp [initialPrice,min_def]
    rw [eq]
    refine ⟨(min_le_right ..).trans ih.1,fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact min_le_left ..
    · exact (min_le_right ..).trans (ih.2 _ he)

theorem solo_partition (F : Tree) (G : Network) :
    Partition F G ∅ ∅ (solo F.R) := by
  refine ⟨empty_subset _,Subset.rfl,disjoint_empty_left _,empty_subset _,empty_subset _,?_,
    ?_,by simp [solo],?_⟩
  · intro j hj
    change j ∈ F.R at hj
    ext i
    simp [solo,block]
    exact fun h => h ▸ hj
  · rintro i _ j ⟨e,he,_⟩; exact False.elim (notMem_empty _ he)
  · refine ⟨[],?_,by simp [OnEdges]⟩
    simpa [solo] using Pairs.nil (upper F G.toEnds)

variable {J : Graph}

theorem initial_spec (g : Limits J G w n Q) :
    Tracks n G (startState n J.n w) J.n J.n 0 := by
  obtain ⟨F,hi,hr,hl,hc,_⟩ := Tree.isolated G.V
  let K : Cycles := fun _ => []
  let m := solo F.R
  let p : ℕ → ℝ := fun _ => initialPrice w
  have br : F.branch = ∅ := by simp [Tree.branch,hi,hl]
  have odd : F.OddTree := ⟨by simp [br],by simp [br]⟩
  have lk : links F K = ∅ := by simp [links,br]
  have des : Design F G K := ⟨hl,fun _ _ => rfl,by simp [br],by simp [lk]⟩
  have ready : Prepared F G K ∅ (F.branch \ ∅) :=
    ⟨des,by simp [lk],empty_subset _,sdiff_subset,fun _ => ⟨0,by simp,by simp⟩⟩
  have dual : Dual F G G.w p := by
    refine ⟨hl,odd,by simp [br],?_⟩
    intro e he
    have ha := (G.bounds _ he).1
    have hb := (G.bounds _ he).2
    rw [←hr] at ha hb
    have ext : External F G.toEnds e := by
      rw [External,Tree.own ha,Tree.own hb]
      exact G.distinct _ he
    rw [Tree.outside _ ext,Tree.height_root _ ha,Tree.height_root _ hb]
    have bound := (initial_bound w).2 _ (g.input.get he)
    exact (add_le_of_nonpos_left (initial_bound w).1).trans bound
  have h : Base F G K ∅ (F.branch \ ∅) p := ⟨ready,dual,by simp,by simp [br]⟩
  have same : F.I = range J.n := hi.trans g.vertices
  have keys : Catalog F.I id (List.range J.n) := same.symm ▸ Catalog.range _
  have fit : F.I ⊆ range (2*G.V.card) := by
    rw [same,g.v]; exact range_mono (by omega)
  have cnt : (solo F.R).deficit = J.n := by simp [solo,Market.deficit,hr,g.v]
  refine ⟨F,K,∅,∅,m,p,0,⟨h,by simp [Complete],solo_partition F G,?_,fit,?_,?_,?_,?_,?_,?_⟩,
    cnt.symm,by simp⟩
  · exact Marked.empty _ _ (fun _ hi => F.roots hi)
  · refine ⟨keys.map (fun i => (i,([]:Ports))),?_⟩
    exact List.pairwise_of_forall_mem_list (fun _ _ _ _ => by simp [hc])
  · have tab : RealizesAt n (startState n J.n w).2.1 F.I p :=
      keys.build (g.size.room fit) (fun _ _ => rfl)
    exact fun _ ht => tab.price ht
  · intro i _; simp [startState,markedAt,Trie.lookup]
  · intro i _; simp [startState,markedAt,Trie.lookup]
  · intro i _; simp [startState,Trie.price,Trie.lookup]
  · exact ⟨∅,empty_subset _,Pairs.nil _,by simp [OnEdges,startState],by simp [m,solo,Market.deficit,hr,g.v]⟩

end
end GM

