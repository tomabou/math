import NR15.Root.Forced
import NR15.Root.Capped
import NR53.Prune

/-! Rule 3 on a support-maximal (rather than maximum-cardinality)
answer. All pruning statements concern the old numerical prices just
after movement and before the observation. -/
set_option autoImplicit false
namespace NR15.Root
open NR53 Finset Locations

variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p}
  {w : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J K : Selection p} {S T U : Selection r} {k : Fin v} {u f : Fin v → ℕ}

theorem empty_site (g : G.Fits D) (short : (G.nodes S).load k ≤ 2)
    (keep : ∀ i ∈ G.star k, (G.move D u).len i ≠ 0)
    (h : Feasible A w (G.move D u) B S) (no : NoNeutral A w D B S)
    (x : Tight A w (G.move D u) B S J T) (done : Closed A w (G.move D u) B S J T)
    (l : G.Local A B S k K U) (a : Tight A w (G.move D u) B S K U) :
    ∀ t ∈ T, G.site t ≠ k := by
  have sub : S \ U ⊆ piece G.site k S :=
    fun i hi => mem_piece.mpr ⟨(mem_sdiff.mp hi).1,l.site i hi⟩
  have eq : piece G.site k S = S \ U := by
    symm
    apply eq_of_subset_of_card_le sub
    rw [l.aug.2.2]
    exact short
  have iso (i) (hi : i ∈ S \ U) (j) (hj : j ∈ S) (s : (G.move D u).same i j) :
      j ∈ S \ U := by
    have ij : G.site i = G.site j := by
      by_contra ne
      obtain ⟨b,hb,diff⟩ := g.separate i j ne
      exact diff (s b (keep b (l.site i hi ▸ hb)))
    rw [← eq]
    exact mem_piece.mpr ⟨hj,ij.symm.trans (l.site i hi)⟩
  have live := forced h (no.reprice _) x done a l.aug.2.2 iso
  intro t ht e
  have t' : t ∈ piece G.site k S := mem_piece.mpr ⟨x.sub ht,e⟩
  rw [eq] at t'
  exact (mem_sdiff.mp t').2 (live ht)

theorem omit_one (g : G.Fits D) (path : G.Paths D)
    (sp : (G.nodes S).special S.card) (lim : G.Maxima A w D B S f)
    (h : Feasible A w D B S) (no : NoNeutral A w D B S)
    (x : Tight A w (G.move D (G.width S f)) B S J T)
    (done : Closed A w (G.move D (G.width S f)) B S J T)
    (hk : k ∈ G.pick S) :
    ∃ i j, G.Omit (G.move D (G.width S f)) T k i j := by
  obtain ⟨le,y⟩ := lim.apply (u := f) g h (fun _ _ => le_rfl)
  by_cases hit : ∃ i ∈ G.star k, (G.move D (G.width S f)).len i = 0
  · obtain ⟨i,hi,z⟩ := hit
    exact ⟨i,i,hi,hi,Or.inl z⟩
  have keep (i) (hi : i ∈ G.star k) : (G.move D (G.width S f)).len i ≠ 0 :=
    fun z => hit ⟨i,hi,z⟩
  obtain ⟨K,U,l,a⟩ := (lim.hit le hk rfl).resolve_left hit
  obtain ⟨deg,eq⟩ := (Sites.special_nodes sp).2 k hk
  have empty := empty_site g (eq.ge.trans deg) keep y no x done l a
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

end NR15.Root
