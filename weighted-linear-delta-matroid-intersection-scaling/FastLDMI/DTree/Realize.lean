import FastLDMI.DTree.Configure

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Local output bound in terms of the side size -/

open Arms.Dag MM Blocking.Emit
variable {j : I} {u : Index I} {v : Index V}

namespace Split
variable {x : Split g}

open Online
variable {E : Matrix Bool Bool K} {F : Matrix Bool V K} {z : Heads g} {w : Finset I}
    {post : Post g K} {fee : Fee g K} {ask : Children g K}
    {g₀ : Kernels} {ε S T' C D : ℝ} {M : ℕ} {U : ℝ}


def feeAt (U : ℝ) (b A M k : ℕ) :=
  U * ((2000000*(b+1)*(A+1+M*(k+1)):ℕ):ℝ)

theorem feeAt_ge {n b A k M : ℕ} {U : ℝ}
    (u : 1 ≤ U) (h : n ≤ 6*(b+1)) (a : b ≤ A) :
    ((400*(b+1)+20:ℕ):ℝ) + bill U n A M k ≤ feeAt U b A M k := by
  have i : n+1 ≤ 7*(b+1) := by omega
  have j : A+n+1+M*(k+1) ≤ 8*(A+1+M*(k+1)) := by omega
  have z : 30000*(n+1)*(A+n+1+M*(k+1)) ≤ 30000*(7*(b+1))*(8*(A+1+M*(k+1))) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ i) j
  unfold Online.bill feeAt
  refine (add_le_add (le_mul_of_one_le_left (by positivity) u) le_rfl).trans ?_
  rw [← mul_add,← Nat.cast_add]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans u)
  rw [Nat.cast_le]
  nlinarith [Nat.zero_le (b*A),Nat.zero_le (b*M*k),Nat.zero_le (M*k),Nat.zero_le (b*M)]

variable [DecidableEq K]

def realize (x : Split g) (v : Index V) (u : Index I) (g₀ : Kernels)
    (a z : Heads g) (E : Matrix Bool Bool K) (F : Matrix Bool V K) (B : Matrix V V K)
    (w : Finset I) (h : V) (ask : Children g K) :=
  let c := x.configure u
  let y := project v u c.value.1 c.value.2 g₀ a z (x.decode h) E F B x.major w h ask
  (⟨y.value,c.cost+y.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.jump,.write]⟩ : Result (Answer V K))

set_option maxHeartbeats 800000 in
theorem realize_ok (real : MM.Realizes g₀ ε S T' C D)
    (sc : Scale C D ε (6*(Fintype.card V+1)) M U) (x : Split g)
    (v : Index V) (u : Index I) (h : V) (t : Alt E) (q : Alt B) (r : Best a z E F B)
    (rs : ∀ i, Pays post fee ask i (dummy K z i)) (f : Default a w post fee) (e : Empty a w post) :
    let y := x.realize v u g₀ a z E F B w h ask
    ∃ j, Witness a E F B h post j y.value ∧
      (y.cost:ℝ) ≤ feeAt U (small g) (Fintype.card V) M (y.value.chosen.card+w.card) +
        ∑ i, fee i (j i) := by
  let c := x.configure u
  let y := project v u c.value.1 c.value.2 g₀ a z (x.decode h) E F B x.major w h ask
  have b : small g ≤ Fintype.card V := by rw [small]; omega
  have k : c.value.2.slots.len ≤ 6*(small g+1) := x.configure_slots u a
  obtain ⟨j,p,o⟩ := project_ok (p:=c.value.2) (j:=x.major) (ψ:=x.decode h) (post:=post) (ask:=ask) (fee:=fee) (w:=w) real (sc.smaller real (k.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ b)))) v u c.value.1 h
    t q r (x.valid u h) rs f e
  have m := feeAt_ge (M:=M) (k:=y.value.chosen.card+w.card) sc.large k b
  have s : ((c.cost+20:ℕ):ℝ) ≤ ((400*(small g+1)+20:ℕ):ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right (x.configure_cost u a) _)
  refine ⟨j,p,?_⟩
  change ((c.cost+y.cost+20:ℕ):ℝ) ≤ feeAt U _ _ _ (y.value.chosen.card+w.card) + _
  change (y.cost:ℝ) ≤ bill U _ _ _ (y.value.chosen.card+w.card) + ∑ i, fee i (j i) at o
  rw [add_right_comm c.cost y.cost 20,Nat.cast_add]
  refine (add_le_add s o).trans ?_
  rw [← add_assoc]
  exact add_le_add m le_rfl

end Split

end
end FastLDMI.DTree
