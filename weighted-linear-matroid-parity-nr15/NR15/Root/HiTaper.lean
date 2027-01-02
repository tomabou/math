import NR15.Root.HiSparse

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Sparse
open NR53.Locations NR53.Snapshot
variable {F : Type} [Field F] {r p e v h g : ℕ} {A : Mat F r p}
  {w c : Fin p → ℤ} {D E : Prices r e} {G : Locations r e v}
  {B J K : Selection p} {S T U : Selection r} {k : Fin v}
  {u f mass : Fin v → ℕ}
  {ρ : Fin e → Fin e} {X : Snapshot r p e} {a : Counts} {l : List ℕ}

def taper (f mass : Fin v → ℕ) (h : ℕ) (k : Fin v) := if mass k ≤ h then f k else 0

theorem down (f mass : Fin v → ℕ) (h : ℕ) (k : Fin v) : taper f mass h k ≤ f k := by
  unfold taper;split <;> omega

theorem omit_one (g : G.Fits D) (path : G.Paths D)
    (sp : (G.nodes S).special S.card) (lim : G.Maxima A w D B S f)
    (low : ∀ k ∈ G.pick S, u k ≤ f k) (atK : u k = f k)
    (h : Feasible A w D B S) (no : NoNeutral A w D B S)
    (x : Tight A w (G.move D (G.width S u)) B S J T)
    (done : Closed A w (G.move D (G.width S u)) B S J T)
    (hk : k ∈ G.pick S) :
    ∃ i j, G.Omit (G.move D (G.width S u)) T k i j := by
  obtain ⟨le,y⟩ := lim.apply g h low
  by_cases hit : ∃ i ∈ G.star k, (G.move D (G.width S u)).len i = 0
  · obtain ⟨i,hi,z⟩ := hit
    exact ⟨i,i,hi,hi,Or.inl z⟩
  have keep (i) (hi : i ∈ G.star k) : (G.move D (G.width S u)).len i ≠ 0 :=
    fun z => hit ⟨i,hi,z⟩
  obtain ⟨K,U,l,a⟩ := (lim.hit le hk atK).resolve_left hit
  obtain ⟨deg,eq⟩ := (NR53.Sites.special_nodes sp).2 k hk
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

theorem sparse_step (past : Cost.High A c X (reduced B S D) a l)
    (b : Clean A c D B S) (ok : G.Fits D) (paths : G.Paths D)
    (red : (G.nodes S).Reduced S.card) (num : D.live.card+1 = v)
    (ord : ¬Root.Sites.common (G.nodes S) S.card) (small : 64*(∑ i, mass i) ≤ S.card*h)
    (lim : G.Maxima A (markedCost c B) D B S f)
    (mov : E = G.move D (G.width S (taper f mass h)))
    (z : Capped A (markedCost c B) E B S J T r g)
    (res : E.Respects T ρ) (simple : (E.fold ρ).Simple T) :
    Cost.High A c X (reduced J T (E.fold ρ)) (a.append (shrinkBill B J)) (l++[r]) ∧
      Clean A c (E.fold ρ) J T ∧
      8*(reduced J T (E.fold ρ)).vertices ≤ 7*(reduced B S D).vertices := by
  have sp := old red ord
  have low (i) (_ : i ∈ G.pick S) : taper f mass h i ≤ f i := down ..
  obtain ⟨le,y⟩ := lim.apply ok b.ready.valid low
  have valid : Feasible A (markedCost c B) E B S := mov.symm ▸ y
  have done := z.all valid (by omega)
  have drop (k) (hk : k ∈ group (G.nodes S) S.card mass h) : ∃ i j, G.Omit E T k i j := by
    rw [mov] at done z ⊢
    obtain ⟨w,p⟩ := mem_filter.mp hk
    exact omit_one ok paths sp lim low (ite_eq_left p) b.ready.valid b.no z.tie done w
  have sub : E.live ⊆ D.live := mov.symm ▸ moved_live G D (G.width S (taper f mass h))
  have mono (i) (hi : i ∈ group (G.nodes S) S.card mass h) (j) (hj : j ∈ group (G.nodes S) S.card mass h) :
      G.color i = G.color j :=
    NR53.Sites.sameColor (mem_filter.mp hi).1 (mem_filter.mp hj).1
  obtain ⟨τ,w,sm⟩ := Locations.prune_group ok mono sub drop
  have old := res.feasible (valid.exchange z.tie)
  let W : Snapshot r p e := ⟨J,T,B,E.fold ρ,(E.fold ρ).live.card+1⟩
  have eq : (reduced B S D).amount c = W.amount c := by
    have u := gains red le
    rw [special_zero sp _,Nat.cast_zero] at u
    rw [← mov] at u
    have d := z.tie.exactCost
    unfold slack potential at d
    simp only [amount,reduced,atBasis,W,potential,Prices.fold_total]
    change _ = cost (markedCost c B) J + cost E.price T + E.total
    omega
  have shr : 8*((E.fold ρ).live.card+1) ≤ 7*(D.live.card+1) := by
    have u : v ≤ 8*(group (G.nodes S) S.card mass h).card := count red ord small
    have : (E.fold ρ).live.card ≤ (E.fold τ).live.card := Prices.fewer res simple w
    omega
  have co : Coherent E S := mov.symm ▸ preserve paths b.ready.coherent le
  have ne : E.Nested := mov.symm ▸ b.ready.nested.moved G (G.width S (taper f mass h))
  have act : Action A c (reduced B S D) W ⟨0,0,0,0,1⟩ :=
    .shrink old eq rfl z.tie.sub shr (Nat.succ_pos _)
  have pre := Prefix.more (Prefix.start b.ready.valid) act
  have path := pre.more (watch old ((E.fold ρ).live.card+1))
  refine ⟨.shrink past ?_ (Nat.zero_lt_succ 0),z.toCut.fold valid co ne done res simple,shr⟩
  simpa only [reduced,Counts.append,Counts.zero,markBill,shrinkBill,zero_add,add_zero] using path


end Sparse
end NR15.Root.High
