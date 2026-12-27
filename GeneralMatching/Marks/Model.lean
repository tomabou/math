import GeneralMatching.Data.Supply

/-!
補題 3 の印の輸送。A は隣接点、D は奇成分、V は奇成分中の頂点、
E は A から D への接続の番号。成分外の印は初めから失う。
-/
namespace GM.Marks
open WM Finset
open Directed (Arc Arcs)
noncomputable section

def adj (E : Nodes) (a b : ℕ → ℕ) : Link := fun i j => ∃ e ∈ E, a e = i ∧ b e = j

structure Market where
  A : Nodes
  D : Nodes
  V : Nodes
  E : Nodes
  a : ℕ → ℕ
  b : ℕ → ℕ
  c : ℕ → ℕ
  links : ∀ i ∈ E, a i ∈ A ∧ b i ∈ D
  belongs : ∀ i ∈ V, c i ∈ D
  feasible : ∃ f, Assign A D (adj E a b) f

abbrev Market.R (m : Market) := adj m.E m.a m.b

def bundle (m : Market) (t : ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ m.V with m.c i = j, t i

/-- The cut certifies the optimality of the retained marks, including against
fractional allocations. The second equation identifies all possible losses. -/
structure Retained (m : Market) (L : ℕ) (u t : ℕ → ℕ) : Prop where
  below : ∀ i ∈ m.V, t i ≤ u i
  outside : ∀ i ∉ m.V, t i = 0
  room : Room m.A m.D m.R L (bundle m t)
  full : ∃ S ⊆ m.A, ∃ J ⊆ m.D, Trapped m.D m.R S J ∧
    (∀ i ∈ m.V, m.c i ∉ J → t i = u i) ∧
    (∑ j ∈ J, bundle m t j) + L*S.card = L*J.card

abbrev Item := ℕ × ℕ × ℕ
abbrev Offer := ℕ × ℕ × ℝ
abbrev Raw := List ℕ × List ℕ × List Offer × List Item
abbrev Task := ℕ × ℕ × ℝ × Raw

def Market.link (m : Market) (i : ℕ) : Item := (i,m.a i,m.b i)
def Market.offer (m : Market) (u : ℕ → ℕ) (i : ℕ) : Offer := (i,m.c i,u i)

structure Data (m : Market) (q L : ℕ) (u : ℕ → ℕ) (r : Raw) : Prop where
  left : Catalog m.A id r.1
  right : Catalog m.D id r.2.1
  marks : Catalog m.V (m.offer u) r.2.2.1
  pairs : Catalog m.E m.link r.2.2.2
  ha : ∀ i ∈ m.A, i < q
  hd : ∀ i ∈ m.D, i < q
  hv : ∀ i ∈ m.V, i < q
  he : ∀ i ∈ m.E, i < q
  scale : L ≤ q
  small : ∀ i ∈ m.V, u i ≤ q

def size (q : ℕ) := 8*q+1
def srcA (i : ℕ) := 4*i+1
def dstD (i : ℕ) := 4*i+2
def srcV (i : ℕ) := 4*i+3
def send (e : Item) : Arc := (4*e.1,srcA e.2.1,dstD e.2.2,0)
def fill (i : ℕ) : Arc := (4*i+1,0,dstD i,0)
def keep (e : Offer) : Arc := (4*e.1+2,srcV e.1,dstD e.2.1,0)
def lose (e : Offer) : Arc := (4*e.1+3,srcV e.1,0,1,0)

def arcs (r : Raw) : Arcs :=
  r.2.2.2.map send ++ (r.2.1.map fill ++ (r.2.2.1.map keep ++ r.2.2.1.map lose))
def payments (L : ℝ) (r : Raw) : Ledger :=
  r.1.map (fun i => (srcA i,0,L)) ++
    (r.2.1.map (fun i => (0,dstD i,L)) ++ r.2.2.1.map (fun i => (srcV i.1,0,i.2.2)))

variable {m : Market} {r : Raw} {q L : ℕ} {u t : ℕ → ℕ}

theorem bundle_sum (m : Market) (t : ℕ → ℕ) (J : Nodes) :
    ∑ j ∈ J, bundle m t j = ∑ i ∈ m.V with m.c i ∈ J, t i := by
  rw [← sum_fiberwise_of_maps_to (s:=m.V.filter (fun i => m.c i ∈ J)) (t:=J)
    (g:=m.c) (fun _ h => (mem_filter.mp h).2)]
  apply sum_congr rfl
  intro j hj
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hj⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

theorem bundle_total (m : Market) (t : ℕ → ℕ) :
    ∑ j ∈ m.D, bundle m t j = ∑ i ∈ m.V, t i := sum_fiberwise_of_maps_to m.belongs t

theorem Data.mem_arcs (h : Data m q L u r) {e : Arc} :
    e ∈ arcs r ↔ (∃ i ∈ m.E, send (m.link i) = e) ∨ (∃ i ∈ m.D, fill i = e) ∨
      (∃ i ∈ m.V, keep (m.offer u i) = e) ∨ (∃ i ∈ m.V, lose (m.offer u i) = e) := by
  simp only [arcs,List.mem_append,(h.pairs.map send).mem,(h.right.map fill).mem,
    (h.marks.map keep).mem,(h.marks.map lose).mem,id_eq]

theorem Data.mem_pay (h : Data m q L u r) {e : Pay} :
    e ∈ payments L r ↔ (∃ i ∈ m.A, (srcA i,0,(L:ℝ)) = e) ∨
      (∃ i ∈ m.D, (0,dstD i,(L:ℝ)) = e) ∨ (∃ i ∈ m.V, (srcV i,0,(u i:ℝ)) = e) := by
  simp only [payments,List.mem_append,(h.left.map _).mem,(h.right.map _).mem,
    (h.marks.map _).mem,id_eq,Market.offer]

theorem Data.pay_size (h : Data m q L u r) : (payments L r).length ≤ 3*q := by
  simp only [payments,List.length_append,List.length_map]
  have := h.left.bound h.ha
  have := h.right.bound h.hd
  have := h.marks.bound h.hv
  omega

theorem Data.arc_size (h : Data m q L u r) : (arcs r).length ≤ 4*q := by
  simp only [arcs,List.length_append,List.length_map]
  have := h.pairs.bound h.he
  have := h.right.bound h.hd
  have := h.marks.bound h.hv
  omega

theorem Data.numbered (h : Data m q L u r) : ((arcs r).map number).Nodup := by
  have t₀ : Catalog m.E (fun i => 4*i) ((r.2.2.2.map send).map number) :=
    (h.pairs.map send).map number
  have t₁ : Catalog m.D (fun i => 4*i+1) ((r.2.1.map fill).map number) :=
    (h.right.map fill).map number
  have t₂ : Catalog m.V (fun i => 4*i+2) ((r.2.2.1.map keep).map number) :=
    (h.marks.map keep).map number
  have t₃ : Catalog m.V (fun i => 4*i+3) ((r.2.2.1.map lose).map number) :=
    (h.marks.map lose).map number
  simp only [arcs,List.map_append,List.nodup_append]
  refine ⟨t₀.nodup (fun i _ j _ he => by omega),⟨t₁.nodup (fun i _ j _ he => by omega),
    ⟨t₂.nodup (fun i _ j _ he => by omega),t₃.nodup (fun i _ j _ he => by omega),?_⟩,?_⟩,?_⟩
  all_goals
    intro i hi j hj eq
    simp only [List.mem_append,t₀.mem,t₁.mem,t₂.mem,t₃.mem] at hi hj
    obtain ⟨a,_,h₁⟩ := hi
    rcases hj with ⟨b,_,h₂⟩ | ⟨b,_,h₂⟩ | ⟨b,_,h₂⟩ <;> omega

theorem Data.shape (h : Data m q L u r) : Directed.Shape (size q) (arcs r) := by
  refine ⟨h.numbered,?_,h.arc_size.trans (by unfold size; omega)⟩
  intro e he
  rcases h.mem_arcs.mp he with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · have := h.he i hi
    have := h.ha _ (m.links i hi).1
    have := h.hd _ (m.links i hi).2
    simp only [send,Market.link,number,src,dst,srcA,dstD,size]
    omega
  · have := h.hd _ hi
    simp only [fill,number,src,dst,dstD,size]; omega
  · have := h.hv _ hi
    have := h.hd _ (m.belongs i hi)
    simp only [keep,Market.offer,number,src,dst,srcV,dstD,size]; omega
  · have := h.hv _ hi
    simp only [lose,Market.offer,number,src,dst,srcV,size]; omega

end
end GM.Marks
