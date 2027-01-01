import FastLDMI.Window.Cost.Toll

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {h : V} {o : Option (Option V)}
variable {w : V → Record V} {keep : V → Bool} {b₀ : Record V}

namespace Cost

def live (z : Trace V) : Finset V := univ.filter z.on
def confirmed (s : State V K) : Finset V := univ.filter fun i => 0 < s.stamp i
def lost (z : Trace V) (t : State V K) := live z \ confirmed t

omit [DecidableEq V] [DecidableEq K] [Field K] in
theorem on : i ∈ live z ↔ z.on i := by simp [live]

omit [DecidableEq V] [DecidableEq K] [Field K] in
theorem key : i ∈ confirmed s ↔ 0 < s.stamp i := by simp [confirmed]

theorem net_sum (q : V → ℤ) (t : State V K) :
    (∑ i ∈ confirmed t, net q t i) = (pairs q t).card := by
  rw [confirmed,Finset.sum_filter]
  have u (i : V) : (if 0 < t.stamp i then net q t i else 0) =
      ∑ j : V, if (i,j) ∈ pairs q t then 1 else 0 := by
    simp only [Power.mem]
    by_cases x : 0 < t.stamp i
    · simp [x,net,Finset.sum_boole]
    simp [x]
  simp_rw [u]
  rw [← sum_product univ univ (fun x => if x ∈ pairs q t then 1 else 0),univ_product_univ]
  simp

theorem net_le (q : V → ℤ) (z : Trace V) (x : Persists s t) :
    (∑ i, restrict z (net q s) i) ≤ (pairs q t).card + Fintype.card V*(lost z t).card := by
  rw [← net_sum]
  have e : (∑ i, restrict z (net q s) i) = ∑ i ∈ live z, net q s i := by
    simp [restrict,live,Finset.sum_filter]
  rw [e]
  have a : live z ⊆ confirmed t ∪ lost z t := by unfold lost; grind
  refine (sum_le_sum_of_subset a).trans ?_
  have h : Disjoint (confirmed t) (lost z t) := by rw [disjoint_left,lost];grind
  rw [sum_union h]
  refine Nat.add_le_add (sum_le_sum fun i _ => net_mono x i) ?_
  have y := sum_le_sum (s := lost z t) (fun i _ => show net q s i ≤ Fintype.card V from card_le_univ _)
  simpa [mul_comm] using y

theorem Draft.fees (a : Draft C z κ) (q : V → ℤ) (x : Persists s t) :
    let N := Fintype.card V
    C.fees z κ q s ≤ unit κ * (13*N + ((pairs q t).card+N*(lost z t).card) +
      700000010*(N+1)*spent C z) := by
  have r := sum_le_sum (s := univ) fun i _ => a.fee q s i
  rw [← Finset.mul_sum,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,
    nsmul_eq_mul,Nat.cast_id,card_univ,mul_comm _ 13] at r
  exact r.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.add_le_add_left (net_le q z x) _) _))

end Cost

end
end FastLDMI.Gliding
