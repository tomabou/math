import GeneralMatching.Step.Clauses

/-! 番号、作業表、乱数列の大きさ。n は二分木の高さ、Q は輸送の寸法の上界。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {p : Indices} {a : Bits} {b : Reals} {c r z : ℕ → Money}


def dimension (v e : ℕ) := 128*(e+v+2)
def depthFor (H v e : ℕ) := Directed.level H (6*dimension v e)

structure Instance (J : Graph) (G : Network) (w : GM.Edges) : Prop where
  vertices : G.V = range J.n
  numbers : G.E = range J.m
  input : Catalog G.E (edgeValue G) w
  perfect : ∃ M, Spans G M

structure Limits (J : Graph) (G : Network) (w : GM.Edges) (n Q : ℕ) : Prop
    extends Instance J G w where
  dim : Q = dimension J.n J.m
  enough : 4*Directed.room (6*Q) ≤ 2^n

variable {J : Graph} {H : ℕ}

theorem Instance.limits (a : Instance J G w) (H : ℕ) :
    Limits J G w (depthFor H J.n J.m) (dimension J.n J.m) :=
  ⟨a,rfl,(Directed.level_spec _ _).2.1⟩

namespace Limits
variable (g : Limits J G w n Q)
include g

theorem v : G.V.card = J.n := by rw [g.vertices,card_range]

theorem count : G.E.card = J.m := by rw [g.numbers,card_range]

theorem size : Space n Q G := by
  have h := g.dim
  unfold dimension at h
  refine ⟨by rw [g.v]; omega,by rw [g.numbers]; exact range_mono (by omega),?_⟩
  have := g.enough
  unfold Directed.room at this
  unfold Marks.size; omega

theorem slots : 2*J.n+J.m ≤ Q := by
  rw [g.dim,dimension]; omega

theorem length : w.length ≤ Q := by rw [g.input.length,g.count]; have := g.slots; omega

theorem big : 4*Directed.room (2*Q) ≤ 2^n := by
  have := g.enough
  unfold Directed.room at *
  omega

theorem radius : Directed.room (2*Q) ≤ Coins.radius J := by
  have := Coins.radius_lower J
  rw [g.dim,dimension,Directed.room]; omega

theorem digits : Coins.digits J ≤ 40*n := by
  have r : 2^Coins.exponent J ≤ 2^n := by
    apply (Coins.radius_upper J).le.trans
    apply le_trans _ g.enough
    rw [g.dim,dimension,Directed.room]; omega
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp r)

theorem rows (nodes : F.I ⊆ range (2*G.V.card)) : Size F G Q := by
  have h := g.dim
  rw [g.v] at nodes
  unfold dimension at h
  refine ⟨by omega,fun i hi => ?_,fun i hi => ?_,?_⟩
  · have := mem_range.mp (nodes hi); omega
  · rw [g.numbers] at hi
    have := mem_range.mp hi; omega
  · have := card_le_card nodes
    rw [card_range] at this
    rw [g.count]; omega

theorem edge_ids : ∀ i ∈ G.E, i < J.m := fun _ hi => mem_range.mp (g.numbers ▸ hi)

theorem node_ids (nodes : F.I ⊆ range (2*G.V.card)) : F.I ⊆ range (2*J.n) := by
  rw [g.v] at nodes; exact nodes

theorem noise (x : Coins.Draw J) :
    RealizesAt n (Coins.bank n (Coins.row x)) (range (2*J.n+J.m)) (Coins.sample x) :=
  Coins.bank_correct x (g.slots.trans g.size.capacity)

end Limits
end
end GM

