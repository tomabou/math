import FastLDMI.TS2.Recursive.Paint

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Recursive

open Tier.Panel Numeric.Entry Numeric.Entry.Code
variable {i : ℕ} {K : Type} [Field K] {B G Q : PairTable i K}
    {A : ChartMat i K} {y : Face i K} {p q : Labels i}
    {T U : Type} [Fintype T] [Fintype U] [DecidableEq T] [DecidableEq U]

open Pulse (cell fmul fsub fneg finv ref bind_time bind_val ref_time ref_val
  fill fill_val fill_time test test_val test_time equal)
variable [DecidableEq K] {L : List (PairTable i K)}

def diagonal (K : Type) [Field K] (p q : Labels i) := do
  let b ← equal (pairs i) p q
  test b (fun _ => ref (1:K)) (fun _ => ref 0)

theorem diagonal_time (K : Type) [Field K] (p q : Labels i) :
    (diagonal K p q).time ≤ 7 := by
  simp only [diagonal,bind_time,equal,test_time,ref_time,ite_self]
  decide

def blank (i : ℕ) (K : Type) [Field K] : Pulse (PairTable i K × K) := do
  let Q ← fill (pairs i) (pairs i) (diagonal K)
  Pulse.join Q 1

theorem blank_val (i : ℕ) (K : Type) [Field K] :
    (blank i K).val = (1,1) := by
  simp only [blank,fill_val,bind_val,Pulse.join,Prod.mk.injEq,and_true]
  ext p q
  simp [diagonal,equal,test_val,Matrix.one_apply]

theorem blank_time (i : ℕ) (K : Type) [Field K] :
    (blank i K).time ≤ 80*(i+1)^2 := by
  have e := fill_time (pairs i) (pairs i) (diagonal_time K)
  rw [pairs_len] at e
  have z : ∀ k : ℕ, k ≤ 6+(i+i)*(8+(i+i)*(7+4)) →
      k+1+4 ≤ 80*(i+1)^2 := by
    intro k hk
    nlinarith only [hk,Nat.zero_le i]
  simp only [blank,bind_time,Pulse.join]
  exact z _ e

def collect (L : List (PairTable i K)) := do
  let X ← blank i K
  Pulse.roll L ref X paint

theorem collect_val (w : ∀ G ∈ L, Localized G) :
    (collect L).val = aggregate L := by
  simp only [collect,bind_val,blank_val,Pulse.roll_val,ref_val]
  induction L with
  | nil => rfl
  | cons G L ih =>
    rw [List.foldr_cons,paint_val (w G List.mem_cons_self)]
    rw [ih (fun H h => w H (List.mem_cons_of_mem _ h)),aggregate]

theorem collect_time (L : List (PairTable i K)) :
    (collect L).time ≤ 600*(L.length+1)*(i+1)^2 := by
  rw [collect,bind_time]
  refine (Nat.add_le_add (Nat.add_le_add_right (blank_time i K) _)
    (Pulse.roll_le L _ paint (n:=1) (fun _ => le_rfl) paint_time)).trans ?_
  nlinarith [Nat.zero_le i,Nat.zero_le (i^2),Nat.zero_le L.length,
    Nat.zero_le (L.length*i),Nat.zero_le (L.length*i^2)]

end Recursive

end
end FastLDMI.TS2
