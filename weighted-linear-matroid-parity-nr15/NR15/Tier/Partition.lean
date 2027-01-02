import NR15.Tier.Combine

/-!
The merge process terminates. A family with all interaction matrices
zero on its parts has only one part, by the connectedness law.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Active.Data
open Finset Factorization Incidence
open scoped Classical
variable {I F : Type} [DecidableEq I] [Field F] [Fintype I]
  {a : Data I F} {S P : Finset (Finset I)} {p : ℤ}

structure Partition (a : Data I F) (P : Finset (Finset I)) : Prop where
  cover : P.biUnion id = univ
  live : ∀ c ∈ P, c.Nonempty
  good : ∀ c ∈ P, a.Ready c
  disj : ∀ c ∈ P, ∀ d ∈ P, c ≠ d → Disjoint c d

theorem Partition.active (u : a.Partition P) (h : a.Laws) (n : ¬ a.Ready univ)
    [Nonempty I] : ∃ S ⊆ P, ∃ p, a.Front S p := by
  let U := (univ : Finset (Edge I)).filter
    (fun e => ∃ d ∈ P, a.amount d e.1 e.2 ≠ 0)
  have ne : U.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨c,hc,_⟩ := mem_biUnion.mp (u.cover.symm ▸ mem_univ i : i ∈ P.biUnion id)
    have proper : c ≠ univ := fun t => n (t ▸ u.good c hc)
    obtain ⟨x,y,r⟩ := h.linked c (u.live _ hc) proper
    exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,c,hc,r⟩⟩
  obtain ⟨e,he,min⟩ := exists_min_image U a.price ne
  let S := P.filter (fun c => ∃ f : Edge I, a.price f = a.price e ∧ a.amount c f.1 f.2 ≠ 0)
  have sub : S ⊆ P := filter_subset _ _
  refine ⟨S,sub,a.price e,fun c hc d hd => u.disj _ (sub hc) _ (sub hd),
    fun c hc => u.good _ (sub hc),?_,?_,fun _ hc => (mem_filter.mp hc).2,?_⟩
  · obtain ⟨c,hc,t⟩ := (mem_filter.mp he).2
    exact ⟨c,mem_filter.mpr ⟨hc,e,rfl,t⟩⟩
  · intro c hc x y lt
    by_contra r
    exact lt.not_ge (min (x,y) (mem_filter.mpr ⟨mem_univ _,c,sub hc,r⟩))
  · intro f hf
    have d : ∑ c ∈ S, a.amount c f.1 f.2 = ∑ c ∈ P, a.amount c f.1 f.2 := by
      apply sum_subset sub
      intro c hc m
      by_contra nz
      exact m (mem_filter.mpr ⟨hc,f,hf,nz⟩)
    have z := h.zero f.1 f.2
    rw [← u.cover, amount, sum_biUnion] at z
    · exact d.trans z
    · exact fun i hi j hj => u.disj _ hi _ hj

def join (P S : Finset (Finset I)) := insert (S.biUnion id) (P \ S)

theorem Front.lt (v : a.Front S p) (sub : S ⊆ P) : (join P S).card < P.card := by
  apply lt_of_le_of_lt (card_insert_le _ _)
  have := card_sdiff_add_card_eq_card sub
  have := v.size
  omega

theorem Partition.join (u : a.Partition P) (h : a.Laws)
    (sub : S ⊆ P) (v : a.Front S p) : a.Partition (Data.join P S) := by
  have sep (d : Finset I) (hd : d ∈ P \ S) : Disjoint d (S.biUnion id) := by
    apply disjoint_left.mpr
    intro i hi t
    obtain ⟨c,hc,g⟩ := mem_biUnion.mp t
    have r := mem_sdiff.mp hd
    have n : d ≠ c := fun e => r.2 (e.symm ▸ hc)
    exact disjoint_left.mp (u.disj _ r.1 _ (sub hc) n) hi g
  constructor
  · apply eq_univ_of_forall
    intro i
    obtain ⟨d,hd,t⟩ := mem_biUnion.mp (u.cover.symm ▸ mem_univ i : i ∈ P.biUnion id)
    by_cases n : d ∈ S
    · exact mem_biUnion.mpr ⟨_,mem_insert_self ..,mem_biUnion.mpr ⟨d,n,t⟩⟩
    · exact mem_biUnion.mpr ⟨d,mem_insert_of_mem (mem_sdiff.mpr ⟨hd,n⟩),t⟩
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · obtain ⟨c,hc⟩ := v.nonempty
      obtain ⟨i,hi⟩ := u.live _ (sub hc)
      exact ⟨i,mem_biUnion.mpr ⟨c,hc,hi⟩⟩
    · exact u.live d (mem_sdiff.mp hd).1
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact v.combine h
    · exact u.good d (mem_sdiff.mp hd).1
  · intro c hc d hd n
    rcases mem_insert.mp hc with rfl|hc <;> rcases mem_insert.mp hd with rfl|hd
    · exact False.elim (n rfl)
    · exact (sep _ hd).symm
    · exact sep _ hc
    · exact u.disj _ (mem_sdiff.mp hc).1 _ (mem_sdiff.mp hd).1 n

theorem initial (base : ∀ i, a.Ready {i}) :
    a.Partition (univ.image (fun i : I => ({i} : Finset I))) := by
  constructor
  · ext i
    simp
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact singleton_nonempty _
  · intro c hc
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    exact base i
  · intro c hc d hd n
    obtain ⟨i,_,rfl⟩ := mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hd
    simpa using n

theorem Laws.complete [Nonempty I] (h : a.Laws) (base : ∀ i, a.Ready {i}) :
    a.Ready univ := by
  by_contra n
  let all := (univ : Finset (Finset (Finset I))).filter (fun P => a.Partition P)
  have ne : all.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,initial base⟩⟩
  obtain ⟨P,hP,min⟩ := exists_min_image all Finset.card ne
  have u := (mem_filter.mp hP).2
  obtain ⟨S,t,p,v⟩ := u.active h n
  exact (v.lt t).not_ge (min (join P S) (mem_filter.mpr ⟨mem_univ _,u.join h t v⟩))

theorem Laws.cover {n : ℕ} [Nonempty I] (h : a.Laws) (base : ∀ i, a.Ready {i})
    (card : ∀ s : Finset (Label I), (∀ x ∈ s, x ∈ a.good) → s.card ≤ 2 * Fintype.card I)
    (bound : ∀ s : Finset (Label I), (∀ x ∈ s, x ∈ a.good) →
      (rows a.col s).card ≤ n) :
    ∃ J : Finset I, 2*J.card ≤ 3*(n-1) ∧ ∀ x ∈ a.good, (x \ J).card ≤ 1 := by
  obtain ⟨s,r⟩ := h.complete base
  have inc (x : Label I) (hx : x ∈ a.good) : x ∈ s := by
    by_contra t
    have k := card (insert x s) (by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact hx
      · exact r.good _ hy)
    rw [card_insert_of_notMem t,r.number,card_univ] at k
    omega
  exact ⟨used a.col s univ,r.bound.pay.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (bound s r.good) _)),
      fun x hx => by simpa using r.bound.single _ (inc x hx)⟩

end NR15.Tier.Active.Data
