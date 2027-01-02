import NR53.FoldCuts

/-! W.3, rule 3. An affected site contracts an incident edge, or else
the maximum tie clears it completely and its two edges have the same
unoriented cut on all remaining singletons. -/
set_option autoImplicit false
namespace NR53.Locations
open Finset

section
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J K : Selection p} {S T U : Selection r} {k : Fin v} {u f : Fin v → ℕ}

theorem empty_site (g : G.Fits D) (short : (G.nodes S).load k ≤ 2)
    (keep : ∀ i ∈ G.star k, (G.move D u).len i ≠ 0)
    (h : Feasible A w (G.move D u) B S) (best : MaxTie A w (G.move D u) B S J T)
    (l : G.Local A B S k K U) (a : Tight A w (G.move D u) B S K U) :
    ∀ x ∈ T, G.site x ≠ k := by
  let R := univ.filter (fun i => G.site i = k)
  have mem (i) : i ∈ R ↔ G.site i = k := by simp [R]
  have closed (x y) (s : (G.move D u).same x y) (hx : x ∈ R) : y ∈ R := by
    by_contra ne
    have hx' := (mem x).mp hx
    obtain ⟨i,hi,diff⟩ := g.separate x y (by
      rw [hx']; exact fun e => ne ((mem y).mpr e.symm))
    exact diff (s i (keep i (hx' ▸ hi)))
  have contains : S \ U ⊆ piece G.site k S :=
    fun i hi => mem_piece.mpr ⟨(mem_sdiff.mp hi).1,l.site i hi⟩
  have eq : piece G.site k S = S \ U := by
    symm
    apply eq_of_subset_of_card_le contains
    rw [l.aug.2.2]; exact short
  have clear : U ∩ R = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨ui,ri⟩ := mem_inter.mp hi
    have h : i ∈ piece G.site k S := mem_piece.mpr ⟨a.sub ui,(mem i).mp ri⟩
    rw [eq] at h
    exact (mem_sdiff.mp h).2 ui
  have bound := best.local_minimum h a R closed
  rw [clear,card_empty] at bound
  exact fun x hx e => (card_pos.mpr
    (show (T ∩ R).Nonempty from ⟨x,mem_inter.mpr ⟨hx,(mem x).mpr e⟩⟩)).not_ge bound

/-- A reassignment internal to the star of k. A zero edge is allowed
to be reassigned to itself, because it is absent from the support. -/
structure Omit (G : Locations r e v) (P : Prices r e) (T : Selection r) (k : Fin v)
    (i j : Fin e) : Prop where
  src : i ∈ G.star k
  dst : j ∈ G.star k
  reason : P.len i = 0 ∨
    (i ≠ j ∧ 0 < P.len j ∧ ∀ x ∈ T, ∀ y ∈ T, sep P x y i ↔ sep P x y j)

theorem omit_one (g : G.Fits D) (path : G.Paths D)
    (sp : (G.nodes S).special S.card) (lim : G.Maxima A w D B S f)
    (h : Feasible A w D B S)
    (best : MaxTie A w (G.move D (G.width S f)) B S J T) (hk : k ∈ G.pick S) :
    ∃ i j, G.Omit (G.move D (G.width S f)) T k i j := by
  obtain ⟨le,y⟩ := lim.apply (u := f) g h (fun _ _ => le_rfl)
  by_cases hit : ∃ i ∈ G.star k, (G.move D (G.width S f)).len i = 0
  · obtain ⟨i,hi,z⟩ := hit
    exact ⟨i,i,hi,hi,Or.inl z⟩
  have keep (i) (hi : i ∈ G.star k) : (G.move D (G.width S f)).len i ≠ 0 :=
    fun z => hit ⟨i,hi,z⟩
  obtain ⟨K,U,l,a⟩ := (lim.hit le hk rfl).resolve_left hit
  obtain ⟨deg,eq⟩ := (Sites.special_nodes sp).2 k hk
  have empty := empty_site g (eq.ge.trans deg) keep y best l a
  have sub : S \ U ⊆ piece G.site k S :=
    fun i hi => mem_piece.mpr ⟨(mem_sdiff.mp hi).1,l.site i hi⟩
  have two : (G.star k).card = 2 := by
    have t : 2 ≤ (G.nodes S).load k := l.aug.2.2 ▸ card_le_card sub
    change (G.nodes S).deg k = 2
    omega
  obtain ⟨i,j,ne,e⟩ := card_eq_two.mp two
  have hi : i ∈ G.star k := by simp [e]
  have hj : j ∈ G.star k := by simp [e]
  exact ⟨i,j,hi,hj,Or.inr ⟨ne,Nat.pos_of_ne_zero (keep j hj),
    fun x hx y hy => path.parallel ne e (empty x hx) (empty y hy)⟩⟩

end

/-! W.3, simultaneous contraction for rule 3. The number of retained
edges is counted on the actual result of folding their lengths. -/
section
variable {r e v : ℕ} {G : Locations r e v} {P D : Prices r e} {S T : Selection r}

theorem moved_live (G : Locations r e v) (D : Prices r e) (u : Fin v → ℕ) :
    (G.move D u).live ⊆ D.live := by
  intro i hi
  simp only [Prices.mem_live,move] at hi ⊢
  omega

variable {C : Selection v}

theorem same_edge (g : G.Fits D) (color : ∀ k ∈ C, ∀ l ∈ C, G.color k = G.color l) (k l : ↥C)
    {i : Fin e} (hk : i ∈ G.star k.val) (hl : i ∈ G.star l.val) : k = l := by
  have c : G.color k.val = G.color l.val :=
    color _ k.property _ l.property
  apply Subtype.ext
  by_contra ne
  exact disjoint_left.mp (g.proper _ _ c ne) hk hl

theorem prune_group (g : G.Fits D) (color : ∀ k ∈ C, ∀ l ∈ C, G.color k = G.color l) (sm : P.live ⊆ D.live)
    (h : ∀ k ∈ C, ∃ i j, G.Omit P T k i j) :
    ∃ f, P.Respects T f ∧ (P.fold f).live.card + C.card ≤ D.live.card := by
  classical
  have a (k : ↥C) := h k.val k.property
  choose i j q using a
  have inj : Function.Injective i := by
    intro k l eq
    apply same_edge g color k l (q k).src
    rw [eq]
    exact (q l).src
  let del := univ.image i
  have sub : del ⊆ D.live := by
    intro x hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    exact Prices.mem_live.mpr (g.positive _ _ (q k).src)
  have count : del.card = C.card := by
    unfold del
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  let f := fun b => if hr : ∃ k, i k = b then j hr.choose else b
  have good (b : Fin e) (hb : b ∈ P.live) :
      f b ∈ P.live ∧ f b ∉ del ∧
        ∀ x ∈ T, ∀ y ∈ T, sep P x y b ↔ sep P x y (f b) := by
    unfold f
    split
    · rename_i hr
      have t := hr.choose_spec
      let k := hr.choose
      have ib : i k = b := t
      have pos := Prices.mem_live.mp hb
      have ne : P.len (i k) ≠ 0 := by rw [ib]; exact pos.ne'
      obtain ⟨diff,live,rel⟩ := (q k).reason.resolve_left ne
      refine ⟨Prices.mem_live.mpr live,?_,?_⟩
      · intro hx
        obtain ⟨l,_,e⟩ := mem_image.mp hx
        have he := same_edge g color l k (q l).src (by rw [e]; exact (q k).dst)
        exact diff ((congrArg i he.symm).trans e)
      · exact fun x hx y hy => (iff_of_eq (congrArg (sep P x y) ib.symm)).trans (rel x hx y hy)
    · rename_i hn
      refine ⟨hb,?_,fun _ _ _ _ => Iff.rfl⟩
      intro hx
      obtain ⟨l,_,e⟩ := mem_image.mp hx
      exact hn ⟨l,e⟩
  have incl : (P.fold f).live ⊆ D.live \ del := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp (P.fold_live f hb)
    exact mem_sdiff.mpr ⟨sm (good c hc).1,(good c hc).2.1⟩
  refine ⟨f,⟨fun b hb => (good b hb).1,fun b hb => (good b hb).2.2⟩,?_⟩
  rw [← count]
  exact (Nat.add_le_add_right (card_le_card incl) _).trans_eq (card_sdiff_add_card_eq_card sub)

theorem prune (g : G.Fits D) (sm : P.live ⊆ D.live)
    (h : ∀ k ∈ G.pick S, ∃ i j, G.Omit P T k i j) :
    ∃ f, P.Respects T f ∧ (P.fold f).live.card + (G.pick S).card ≤ D.live.card := by
  exact prune_group g
    (fun _ a _ b => Sites.sameColor (x := G.nodes S) (t := S.card) a b) sm h

end

end NR53.Locations
