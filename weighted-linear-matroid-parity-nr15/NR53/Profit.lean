import NR53.Critical
import NR53.Selections
import NR53.Prefix

/-! Exact incidence accounting for a simultaneous move. -/
set_option autoImplicit false
namespace NR53.Locations
open Finset
variable {r p v e : ℕ} {G : Locations r e v} {S : Selection r}
  {D : Prices r e} {u : Fin v → ℕ}

def nodes (G : Locations r e v) (S : Selection r) : Sites v :=
  ⟨fun k => (piece G.site k S).card,fun k => (G.star k).card,G.color⟩

def pick (G : Locations r e v) (S : Selection r) :=
  (G.nodes S).chosen S.card

def width (G : Locations r e v) (S : Selection r) (f : Fin v → ℕ) :=
  fun k => if k ∈ G.pick S then f k else 0

theorem share (G : Locations r e v) (S : Selection r) (f : Fin v → ℕ)
    (k l : Fin v) (a : 0 < G.width S f k) (b : 0 < G.width S f l) :
    G.color k = G.color l := by
  unfold width at a b
  split at a <;> [skip; omega]
  split at b <;> [skip; omega]
  exact Sites.sameColor (x := G.nodes S) (t := S.card) (by assumption) (by assumption)

theorem load_sum (G : Locations r e v) (S : Selection r) (u : Fin v → ℕ) :
    (∑ i ∈ S, u (G.site i)) = ∑ k, (G.nodes S).load k * u k := by
  rw [← sum_piece G.site S (fun i => u (G.site i))]
  apply sum_congr rfl
  intro k _
  change _ = (piece G.site k S).card * u k
  calc
    _ = ∑ _ ∈ piece G.site k S, u k :=
      sum_congr rfl (fun _ hi => congrArg u (mem_piece.mp hi).2)
    _ = _ := by rw [sum_const,smul_eq_mul]

theorem loss_sum (G : Locations r e v) (S : Selection r) (u : Fin v → ℕ) :
    (∑ i, G.drop u i) = ∑ k, (G.nodes S).deg k * u k := by
  unfold drop
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  unfold toll
  rw [← sum_filter]
  simp [nodes]

theorem rise (legal : G.Legal D u) (S : Selection r) :
    cost (G.move D u).price S - cost D.price S + (G.move D u).total - D.total =
     (∑ k, ((G.nodes S).load k:ℤ)*u k) - ∑ k, ((G.nodes S).deg k:ℤ)*u k := by
  have a := congrArg (fun n : ℕ => (n:ℤ)) (G.load_sum S u)
  have b := congrArg (fun n : ℕ => (n:ℤ)) (G.loss_sum S u)
  push_cast at a b
  have term (i) : ((D.len i-G.drop u i:ℕ):ℤ) = D.len i - (G.drop u i:ℤ) :=
    Nat.cast_sub (legal i)
  simp only [move,cost,Prices.total,sum_add_distrib,term,sum_sub_distrib,a,b]
  omega

def profit (G : Locations r e v) (S : Selection r) (f : Fin v → ℕ) :=
  ∑ k ∈ G.pick S, (G.nodes S).excess k * f k

theorem gains (h : (G.nodes S).Reduced S.card) {f : Fin v → ℕ}
    (legal : G.Legal D (G.width S f)) :
    cost (G.move D (G.width S f)).price S - cost D.price S +
      (G.move D (G.width S f)).total - D.total = G.profit S f := by
  rw [rise legal,← sum_sub_distrib,profit,Nat.cast_sum]
  apply Eq.trans (sum_subset (subset_univ (G.pick S)) ?_).symm
  · apply sum_congr rfl
    intro k hk
    rw [width,ite_eq_left hk,Sites.excess,Nat.cast_mul,
      Nat.cast_sub (Sites.beneficial h k hk),sub_mul]
  · intro k _ hk
    simp [width,hk]

theorem special_zero (sp : (G.nodes S).special S.card) (f : Fin v → ℕ) :
    G.profit S f = 0 := by
  apply sum_eq_zero
  intro i hi
  have eq := ((Sites.special_nodes sp).2 i hi).2
  simp [Sites.excess,eq]

theorem common_gain (h : (G.nodes S).Reduced S.card)
    (ord : ¬ (G.nodes S).special S.card) (δ : ℕ) :
    S.card * δ ≤ 16 * G.profit S (fun _ => δ) := by
  rw [profit,← sum_mul]
  exact Sites.w5 h ord δ

end NR53.Locations
