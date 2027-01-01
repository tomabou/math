import FastLDMI.Numeric.Requests
import FastLDMI.Numeric.Metric

/-!
# Integer changes of length and price

The total distance removed from a path is the sum of the two endpoint
increments plus twice a nonnegative integer. This proves simultaneously
the two-endpoint inequality and preservation of price parity.
-/

namespace FastLDMI.Numeric.Tree

open Finset LDMI
open scoped symmDiff

variable {T V : Type} [DecidableEq V] (B : Tree T V) (d : V → ℕ)

def crossing (v x y : V) := (B.incident v).filter fun e => B.split e x y

def gain (U : Finset T) := ∑ v ∈ B.verts, B.excess U v * d v

variable {B d} {U : Finset T} {x y v : V}

omit [DecidableEq V] in
theorem Shape.shorten (s : B.Shape) (d : V → ℕ) : (B.shorten d).Shape :=
  ⟨s.size,s.src_mem,s.dst_mem,s.placed,s.colored,s.cuts,s.route⟩

omit [DecidableEq V] in
theorem OddCuts.shorten (o : B.OddCuts U) (d : V → ℕ) : (B.shorten d).OddCuts U := by
  intro e he pos
  exact o _ he (Nat.lt_of_lt_of_le pos (Nat.sub_le _ _))

namespace Shape

variable (s : B.Shape)
include s

theorem route_card (hv : v ∈ B.verts) (hx : x ∈ B.verts) :
    (B.crossing v v x).card = if v = x then 0 else 1 := by
  by_cases eq : v = x
  · simp [eq,crossing,split]
  rw [if_neg eq,card_eq_one]
  obtain ⟨a,⟨ha,t,r⟩,uniq⟩ := s.route _ hv _ hx eq
  refine ⟨a,?_⟩
  ext e
  rw [crossing,mem_filter,mem_incident,mem_singleton]
  exact ⟨fun ⟨⟨m,p⟩,q⟩ => uniq _ ⟨m,p,q⟩,by rintro rfl; exact ⟨⟨ha,t⟩,r⟩⟩

omit s [DecidableEq V] in
private theorem bool_cut : ∀ a b c : Bool,
    (b ≠ c ↔ (a ≠ b ∧ ¬a ≠ c) ∨ (a ≠ c ∧ ¬a ≠ b)) := by decide

theorem crossing_parity (hv : v ∈ B.verts) (hx : x ∈ B.verts)
    (hy : y ∈ B.verts) (ne : x ≠ y) :
    (B.crossing v x y).card =
      (if x = v then 1 else 0) + (if y = v then 1 else 0) +
        2*((B.crossing v x y).card / 2) := by
  have eq : B.crossing v x y = B.crossing v v x ∆ B.crossing v v y := by
    ext e
    simp only [crossing,split,mem_filter,mem_symmDiff]
    have h := bool_cut (B.side e v) (B.side e x) (B.side e y)
    tauto
  have p := parity_xor (B.crossing v v x) (B.crossing v v y)
  rw [← eq,s.route_card hv hx,s.route_card hv hy] at p
  split_ifs at * <;> grind

theorem crossing_sum (d : V → ℕ) (x y v : V) :
    (B.crossing v x y).card * d v =
      (∑ e ∈ B.edges.filter (fun e => B.split e x y), if B.src e = v then d v else 0) +
      (∑ e ∈ B.edges.filter (fun e => B.split e x y), if B.dst e = v then d v else 0) := by
  have h : (B.crossing v x y).card * d v = ∑ _ ∈ B.crossing v x y, d v := by simp
  rw [h,crossing,incident,← sum_add_distrib,sum_filter,sum_filter,sum_filter]
  apply sum_congr rfl
  intro e he
  have := s.distinct he
  unfold touches
  split_ifs <;> grind

theorem weighted_crossing (d : V → ℕ) (x y : V) :
    (∑ v ∈ B.verts, (B.crossing v x y).card * d v) =
      ∑ e ∈ B.edges, if B.split e x y then d (B.src e) + d (B.dst e) else 0 := by
  simp only [s.crossing_sum]
  rw [sum_add_distrib,sum_comm,sum_comm (s:=B.verts),← sum_add_distrib,sum_filter]
  apply sum_congr rfl
  intro e he
  rw [sum_ite_eq _ (B.src e) d, sum_ite_eq _ (B.dst e) d,
      if_pos (s.src_mem _ he),if_pos (s.dst_mem _ he)]

theorem ends (d : V → ℕ) (hx : x ∈ B.verts) (hy : y ∈ B.verts) (ne : x ≠ y) :
    ∃ k : ℕ, (∑ v ∈ B.verts, (B.crossing v x y).card * d v) = d x + d y + 2*k := by
  refine ⟨∑ v ∈ B.verts, (B.crossing v x y).card / 2 * d v,?_⟩
  have h (v) (hv : v ∈ B.verts) : (B.crossing v x y).card * d v =
      (if x = v then d v else 0) + (if y = v then d v else 0) +
        2*((B.crossing v x y).card / 2 * d v) := by
    have w := congrArg (fun a => a * d v) (s.crossing_parity hv hx hy ne)
    simpa [Nat.add_mul,ite_mul,Nat.mul_assoc] using w
  rw [sum_congr rfl h,sum_add_distrib,sum_add_distrib,
    sum_ite_eq _ x d,sum_ite_eq _ y d,if_pos hx,if_pos hy,mul_sum]

theorem path (legal : B.Legal d) (hx : x ∈ B.verts) (hy : y ∈ B.verts)
    (ne : x ≠ y) :
    ∃ k : ℕ, (B.shorten d).metric x y + (d x + d y + 2*k) = B.metric x y := by
  obtain ⟨k,e⟩ := s.ends d hx hy ne
  refine ⟨k,?_⟩
  rw [← e,s.weighted_crossing]
  change (∑ e ∈ B.edges, if B.split e x y then B.len e - (d (B.src e) + d (B.dst e)) else 0)
    + _ = ∑ e ∈ B.edges, if B.split e x y then B.len e else 0
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  have := legal e he
  split <;> omega

theorem shrink (legal : B.Legal d) :
    (B.shorten d).lengthSum + ∑ v ∈ B.verts, B.degree v * d v = B.lengthSum := by
  rw [s.weighted_degree]
  unfold lengthSum
  change (∑ e ∈ B.edges, (B.len e - (d (B.src e) + d (B.dst e)))) + _ = _
  rw [← sum_add_distrib]
  exact sum_congr rfl (fun e he => Nat.sub_add_cancel (legal e he))

theorem balance (legal : B.Legal d)
    (good : ∀ v ∈ B.verts, B.degree v ≤ B.number U v ∨ d v = 0) :
    (∑ i ∈ U, d (B.pos i)) + (B.shorten d).lengthSum = B.lengthSum + B.gain d U := by
  have eq : (∑ v ∈ B.verts, B.number U v * d v) =
      (∑ v ∈ B.verts, B.degree v * d v) + B.gain d U := by
    rw [gain,← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    rcases good v hv with h|h
    · rw [← Nat.add_mul,excess,Nat.add_sub_of_le h]
    · simp [h]
  rw [← s.weighted_number,eq]
  have := s.shrink legal
  omega

end Shape
end FastLDMI.Numeric.Tree
