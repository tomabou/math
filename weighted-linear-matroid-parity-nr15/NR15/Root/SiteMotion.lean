import NR15.Root.Sites

/-! Restrict motions to light sites in the sparse case. Common motions
cost one unit of height and require no search for local endpoints. -/
set_option autoImplicit false
namespace NR15.Root.Sites
open NR53 Finset Locations
variable {F : Type} [Field F] {r p e v h : ℕ} {A : Mat F r p}
  {w c : Fin p → ℤ} {D : Prices r e} {G : Locations r e v}
  {B J : Selection p} {S T : Selection r} {k : Fin v}
  {f mass : Fin v → ℕ}

def picked (G : Locations r e v) (S : Selection r) (mass : Fin v → ℕ) (h : ℕ) :=
  choose (G.nodes S) S.card mass h

def width (G : Locations r e v) (S : Selection r) (mass : Fin v → ℕ) (h : ℕ)
    (f : Fin v → ℕ) (k : Fin v) :=
  if k ∈ picked G S mass h then f k else 0

def gain (G : Locations r e v) (S : Selection r) (mass : Fin v → ℕ) (h : ℕ) :=
  ∑ k ∈ picked G S mass h, (G.nodes S).excess k

theorem safe (g : G.Fits D) (b : Feasible A w D B S)
    (rm : ∀ k ∈ picked G S mass h, G.Room A w D B S k (f k)) :
    let d := width G S mass h f
    G.Legal D d ∧ Feasible A w (G.move D d) B S := by
  have ok (i) : G.Room A w D B S i (width G S mass h f i) := by
    unfold width
    split
    · exact rm _ (by assumption)
    exact zero_room b _ _
  have share (i j) (a : 0 < width G S mass h f i) (b : 0 < width G S mass h f j) :
      G.color i = G.color j := by
    unfold width at a b
    split at a <;> [skip; omega]
    split at b <;> [skip; omega]
    exact color (x := G.nodes S) (t := S.card) (mass := mass) (h := h)
      (by assumption) (by assumption)
  have le := g.legal share (fun k => (ok k).1)
  exact ⟨le,(move_iff g le b).mpr (fun k => (ok k).2)⟩

theorem ordinary_safe (g : G.Fits D) (co : Coherent D S)
    (b : Feasible A (markedCost c B) D B S) (done : Exhausted A (markedCost c B) D B S)
    (mass : Fin v → ℕ) (h : ℕ) :
    let d := width G S mass h (fun _ => 1)
    G.Legal D d ∧ Feasible A (markedCost c B) (G.move D d) B S :=
  safe g b (fun i _ => first_room g co b done i)

theorem rise_ordinary (a : common (G.nodes S) S.card)
    (le : G.Legal D (width G S mass h (fun _ => 1))) :
    let E := G.move D (width G S mass h (fun _ => 1))
    cost E.price S - cost D.price S + E.total - D.total = gain G S mass h := by
  dsimp only
  rw [rise le,← sum_sub_distrib,gain,Nat.cast_sum]
  apply Eq.trans (sum_subset (subset_univ (picked G S mass h)) ?_).symm
  · apply sum_congr rfl
    intro k hk
    rw [width,ite_eq_left hk,NR53.Sites.excess,Nat.cast_sub ((ordinary a mass h).2 k hk).le]
    simp
  · intro k _ hk
    simp [width,hk]

theorem rise_special (red : (G.nodes S).Reduced S.card)
    (a : ¬common (G.nodes S) S.card) (small : 32*(∑ i, mass i) ≤ S.card*h)
    (le : G.Legal D (width G S mass h f)) :
    let E := G.move D (width G S mass h f)
    cost E.price S - cost D.price S + E.total - D.total = 0 := by
  dsimp only
  rw [rise le,← sum_sub_distrib]
  apply sum_eq_zero
  intro k _
  unfold width
  split
  · rename_i hk
    rw [((special red a small).2 k hk).2.2,sub_self]
  simp

theorem omit_light (g : G.Fits D) (path : G.Paths D) (red : (G.nodes S).Reduced S.card)
    (a : ¬common (G.nodes S) S.card) (small : 32*(∑ i, mass i) ≤ S.card*h)
    (lim : G.Critical A w D B S k (f k))
    (y : Feasible A w (G.move D (width G S mass h f)) B S)
    (no : NoNeutral A w D B S)
    (x : Tight A w (G.move D (width G S mass h f)) B S J T)
    (done : Closed A w (G.move D (width G S mass h f)) B S J T)
    (hk : k ∈ picked G S mass h) :
    ∃ i j, G.Omit (G.move D (width G S mass h f)) T k i j := by
  by_cases hit : ∃ i ∈ G.star k, (G.move D (width G S mass h f)).len i = 0
  · obtain ⟨i,hi,z⟩ := hit
    exact ⟨i,i,hi,hi,Or.inl z⟩
  have keep (i) (hi : i ∈ G.star k) :
      (G.move D (width G S mass h f)).len i ≠ 0 :=
    fun z => hit ⟨i,hi,z⟩
  have val : width G S mass h f k = f k := by simp [width,hk]
  rcases lim.event with ⟨i,hi,t⟩|⟨K,U,l,s⟩
  · have lo := G.toll_le (width G S mass h f) k i
    rw [toll,ite_eq_left hi,val] at lo
    exact (keep i hi (Nat.sub_eq_zero_of_le (t.le.trans lo))).elim
  have a' : Tight A w (G.move D (width G S mass h f)) B S K U := l.tie (by rw [val,s])
  obtain ⟨_,deg,eq⟩ := (special red a small).2 k hk
  have empty := empty_site g (eq.ge.trans deg) keep y no x done l a'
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

end NR15.Root.Sites
