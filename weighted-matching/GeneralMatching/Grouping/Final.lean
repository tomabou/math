import GeneralMatching.Grouping.SaveCode

/-! 一度の縮約・輸送・保存の統合。 -/
namespace GM
open Finset Peel Marks
noncomputable section

variable {g : Ends} {F : Tree} {G : Network} {K L : Cycles}
  {V E T U S H A B N : Nodes} {n i j e u v : ℕ} {q : List Ports}
  {z : Peel.Record}


open WM
variable {p : Near.Plan} {k Q D : ℕ} {a : Crop} {d : ℕ → ℕ}
  {y : ℕ → ℝ} {r : Listing}

namespace ReadyCrop
variable (b : ReadyCrop n Q a F G K T y d) (s : Space n Q G)
  (h : Layout F (upper F G.toEnds) T N L n z A B H) (c : Catalog N (named L) r)
  (sn : N ⊆ range (2*G.V.card)) (old : ∀ i ∉ N, L i = K i)
  (f : Frame F G K T) (good : Near.Good p n) (width : D ≤ Q)

include b s

theorem sizes :
    a.1.length + cells a.1 + a.2.1.length + a.2.2.1.length + a.2.2.2.1.length ≤ 5*Q := by
  have := b.order.count b.design
  have hi := b.order.keys.bound (fun i hi => (mem_range.mp (b.space hi)).trans_le s.small)
  have := b.roots.bound (fun i hi => (mem_range.mp (b.space (F.roots hi))).trans_le s.small)
  have := b.edges.bound (fun i hi => mem_range.mp (s.edges (b.sub hi)))
  rw [numbered,List.length_map] at hi
  rw [b.price.length,← b.order.length]; omega

theorem extend (split : Split (upper F G.toEnds) n T z A B H) :
    ∃ N L, Layout F (upper F G.toEnds) T N L n z A B H ∧
      Catalog N (named L) (freeNames n (2*G.V.card) a.1 z.2) ∧
      N ⊆ range (2*G.V.card) ∧ ∀ i ∉ N, L i = K i :=
  assign_names split (fun _ he => b.design.upper _ (b.sub he)) b.order b.design.odd
    b.space (by rw [b.design.leaves]) s.limit

include h c sn old f good width in
theorem collect_time (k : ℕ) :
    (P.collect p).time ((n,Q,k,D),a,z,r) ≤ Marks.cost p n + (8000*n+10000)*Q+1300 := by
  have h1 := b.sizes s
  have ord := h.ordered b.order c old
  have len := ord.keys.bound (fun i hi => (mem_range.mp (h.space b.space sn hi)).trans_le s.small)
  rw [numbered,List.length_map] at len
  have hm := (ord.count ((h.contract old).prepare f).toDesign).trans len
  rw [cells,List.map_append,List.sum_append] at hm
  change cells r + cells a.1 ≤ Q at hm
  rw [List.length_append] at len
  have left := (P.supply_time n z.1.1 r a.2.2.2.2 a.2.2.1 a.2.2.2.1).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show _ ≤ 7*Q by omega)) _)
  have mid := P.account_time (k:=k) (b.input s h c sn width) good s.big
  have right := (P.save_time n a z.1.2 r (account p n Q k D
    (supply n z.1.1 r a.2.2.2.2 a.2.2.1 a.2.2.2.1))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (show _ ≤ 6*Q by omega)) _)
  unfold P.collect
  scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at mid
  ring_nf at left right mid ⊢
  omega

end ReadyCrop

def gatherCost (p : Near.Plan) (n : ℕ) := Marks.cost p n + (9700*n+12000)*2^n + 1800

theorem gatherCost_bound (p : Near.Plan) : Growth.Bound p.D p.degree (gatherCost p) := by
  have small := (((Growth.Bound.log p.D).times 9700).plus 12000).mul (Chain.pow_bound p.Dpos)
  exact (((Marks.cost_bound p).add small).plus 1800).cast (by unfold Near.Plan.degree; omega)

def Progress (G : Network) (n k d a : ℕ) (result : ℕ × Stage) :=
  ∃ u, Phase.Success G.V.card k d a result.1 u ∧
    Tracks n G result.2 (Phase.next k result.1) result.1 (Phase.reset k result.1 u)

theorem harvest_spec (b : ReadyCrop n Q a F G K T y d) (s : Space n Q G)
    (ok : Independent (upper F G.toEnds) T) (split : Split (upper F G.toEnds) n T z A B H)
    (good : Near.Good p n) (width : D ≤ Q) {def0 sum0 : ℕ}
    (step : ∀ m t, Region (upper F G.toEnds) F.R T m → Retained m D d t →
      Phase.Success G.V.card k def0 sum0 m.deficit (∑ i ∈ m.V, t i) ∧
      Marked F G m (Phase.width G.V.card (Phase.next k m.deficit)) (restart k m.deficit t)) :
    Progress G n k def0 sum0 (harvest p n Q k D G.V.card a z) ∧
    (P.harvest p).time ((n,Q,k,D),G.V.card,a,z) ≤ gatherCost p n := by
  obtain ⟨N,L,h,c,sn,old⟩ := b.extend s split
  have f : Frame F G K T := ⟨b.design,b.sub,b.ext,ok⟩
  obtain ⟨t,pick⟩ := account_spec (b.input s h c sn width) good s.big k
  obtain ⟨success,signed⟩ := step _ _ h.region pick.keep
  refine ⟨⟨_,?_,b.save_ok s h c sn old f pick signed⟩,?_⟩
  · exact pick.eq.symm ▸ success
  · have he := b.collect_time s h c sn old f good width k
    have length := b.sizes s
    have small := s.small
    have name := P.freeNames_time n (2*G.V.card) a.1 z.2
    have a1 := Nat.mul_le_mul_left n (show a.1.length ≤ 5*Q by omega)
    have a2 := Nat.mul_le_mul_left n small
    have a3 := Nat.mul_le_mul_left n s.capacity
    have := s.capacity
    unfold P.harvest gatherCost
    scalar_time
    simp only [WM.Machine.Code.nat_time]
    ring_nf at name he a1 a2 a3 ⊢
    omega

end
end GM

