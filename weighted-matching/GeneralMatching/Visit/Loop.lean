import GeneralMatching.Visit.Walk

/-! 一度の走査の正当性・停止・費用。全葉を引数にせず、指定された根の列だけから開始する。 -/
namespace GM.Visit
open Finset WM Search Owner Alarm
noncomputable section
variable {F H : Tree} {G : Network} {K : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d : ℕ} {S T U : Nodes}
  {l r m : List ℕ}
variable {c : Rings} {x : Stack} {p : Ports}

open WM.Machine WM.Machine.Code

def expense (n : ℕ) (F : Tree) (x : Stack) := 250*(n+1)*credit F x

theorem tick (d : Design F G K) (data : Hinges n F K c)
    (inv : Front F S x) :
    Continues (Front F S) (Catalog S id) (remaining F) (expense n F)
      (fun _ => 0) (fun _ => 0) x (P.step.time (((n,k),c,l),x)) (step n c x) := by
  obtain ⟨_|⟨i,u⟩,r⟩ := x
  · have ht := P.step_empty ((n,k),c,l) r
    refine ⟨inv.finished,?_⟩
    simp only [expense,credit,remaining,List.map_nil,List.sum_nil,List.length_nil,
      Nat.mul_zero,Nat.sub_zero,Nat.zero_add,Nat.mul_one,Nat.add_zero]
    omega
  · have hi := inv.small _ List.mem_cons_self
    have ht := P.step_time ((n,k),c,l) i u r
    have eq := data.at_node hi
    simp only [eq] at ht
    obtain ⟨len,a⟩ := inv.less d
    simp only [step,List.head?_cons,List.tail_cons,Option.elim,eq]
    refine ⟨inv.step d,by omega,?_⟩
    unfold expense
    rw [←a]
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.add_mul]
    omega

theorem leaves_ok (d : Design F G K) (data : Hinges n F K c)
    (sub : T ⊆ F.R) (cat : Catalog T id l) (parts : Parts S T F.tips) (enough : S.card ≤ k) :
    Catalog S id (leaves n k c l) ∧
    P.leaves.time ((n,k),c,l) ≤ 1000*(n+1)*S.card + 250*(n+1)+65 := by
  obtain ⟨small,cost⟩ := start_size sub cat parts d
  have hh := loop_result P.gas P.init P.step ((n,k),c,l) (Front F S) (Catalog S id)
    (remaining F) (expense n F) (fun _ => 0) (fun _ => 0)
    (Front.init sub cat parts) (by dsimp only; omega) (fun _ inv => tick d data inv)
  obtain ⟨r,eq,res,tm⟩ := hh
  change trace n k c l = .inr r at eq
  rw [leaves,eq]
  refine ⟨res,?_⟩
  change P.trace.time ((n,k),c,l) + 0 ≤ _ at tm
  have ht : P.gas.time ((n,k),c,l) + P.init.time ((n,k),c,l) ≤ 45 := by
    unfold P.gas P.init; scalar_time; rw [nat_time]; omega
  have le := Nat.mul_le_mul_left (250*(n+1)) cost
  unfold P.leaves
  rw [time_caseSum]; dsimp only; rw [eq]
  scalar_time
  simp only [Sum.elim,expense] at *
  rw [Nat.mul_add (250*(n+1)),Nat.mul_one,show 250*(n+1)*(4*S.card) = 1000*(n+1)*S.card by ring] at le
  omega

end
end GM.Visit

