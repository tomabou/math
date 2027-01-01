import FastLDMI.Blocking.Pipe.Scalar.SplitRank

/-! Certification of the extended inner rank.  All chunks of an input are evaluated by the very same field algorithm. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K]
    {a b c i j k n t m r ε δ G C H A B P : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

theorem splitRank_run (v : TileRule s b A B H P) (q : 0 < H) (h : H ≤ P) (d : 0 < B)
    (rs : List V) (cs : List W) (r : rs.length ≤ A) (c : cs.length ≤ B)
    (u : Buffer V W K) :
    (splitRank s b H rs cs u).value = (fun i j => u.value (rs.get i) (cs.get j)) ∧
    (splitRank s b H rs cs u).cost ≤ (u.pending.length/H+1)*(400*P) := by
  have j := (Nat.mul_le_mul r c).trans v.area
  have a := (Nat.le_mul_of_pos_right _ d).trans v.area
  have p := v.work
  induction k₀ : u.pending.length using Nat.strong_induction_on generalizing u with
  | h l ih =>
    let left : Buffer V W K := ⟨u.base,u.pending.take H⟩
    let right : Buffer V W K := ⟨fun _ _ => 0,u.pending.drop H⟩
    have g : left.pending.length ≤ H := by simp [left]
    obtain ⟨x,y⟩ := v.run left rs cs r c g
    have t := front_cost H u.pending
    change (front H u.pending).cost ≤ 32*(left.pending.length+1) at t
    rw [splitRank]
    simp only [front_value]
    split
    next f =>
      have i := List.length_pos_of_ne_nil f.2
      rw [List.length_drop] at i
      have e : right.pending.length = l-H := by simp [right,k₀]
      obtain ⟨m,z⟩ := ih (l-H) (by omega) right e
      obtain ⟨w,o⟩ := addRows_eq (tile s b left rs cs).value (splitRank s b H rs cs right).value
      change _ ∧ _ ≤ (l/H+1)*(400*P)
      constructor
      · rw [w,x,m]
        funext i j
        have b := List.take_append_drop H u.pending
        dsimp only [left,right,Buffer.value]
        conv_rhs => rw [← b]
        simp only [delta,List.map_append,List.sum_append,zero_add,add_assoc]
      rw [Nat.div_eq_sub_div q (by omega : H ≤ l),Nat.add_mul (_+1),one_mul]
      simp only [left,right] at y o z
      scalar_charges
    next f =>
      have b : u.pending.drop H = [] := by by_contra z; exact f ⟨q,z⟩
      have e : u.pending.take H = u.pending := by simpa [b] using List.take_append_drop H u.pending
      constructor
      · exact x.trans (by simp [left,e])
      rw [Nat.add_mul,one_mul]
      simp only [left] at y
      scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar

