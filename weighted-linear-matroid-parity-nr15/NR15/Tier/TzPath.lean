import NR15.Tier.TzDistance
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Radius NR15.Chamber
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Front Phys Classical Finset
open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {F : Type} [Field F] [DecidableEq F] {n a b : ℕ}
  {ι : Type*} {time : ι → ℝ} {n₀ a₀ b₀ : ι → ℕ}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → Camp F} {u₀ : ι → Sparse.Stage F}
  {s₁ : ι → ℕ → Camp F} {t₁ : ι → ℕ → ℕ}
set_option maxHeartbeats 1200000

theorem paid_path (x : ι → Sparse.Input F)
    (t : ∀ i, Extent (n₀ i) (a₀ i) (x i).1.1)
    (v : ∀ i, (x i).1.2.1 = (n₀ i,a₀ i))
    (j : ∀ i, s₁ i 0 = begin (prep (x i)) (x i).2.2)
    (q : ∀ i, ∀ k < (x i).limit, Leg (n₀ i) (a₀ i) (prep (x i)) k
      (s₁ i k) (s₁ i (k+1)) (t₁ i k))
    (g : ∀ i, b₀ i = ∑ k ∈ range (x i).limit,t₁ i k) :
    Paid F x (fun i => encode (s₁ i (x i).limit)) (fun i => distance (n₀ i) (a₀ i) (b₀ i)) := by
  let T := fun i => distance (n₀ i) (a₀ i) (b₀ i)
  let R := fun i => (x i).limit
  let U := fun i k => fare (n₀ i) (a₀ i) (t₁ i k)
  let y := fun i => (prep (x i),(x i).2.2)
  have r := Paid.input (F:=F) (a:=x) (T:=T)
  have b : Budget T := fun _ => distance_pos ..
  have p : Paid F x y T := ((paid_prep x t).mono (fun _ => room ..)).pair r.snd.snd
  have z := ((paid_begin y v (fun i => (t i).width) (fun i => (t i).blocks)).mono
    (fun i => room _ _ (b₀ i))).congr (fun i => congrArg encode (j i).symm)
  have a : Paid F y (fun i => encode (s₁ i (R i))) T := by
    refine Paid.amortized (s:=fun i k => encode (s₁ i k)) (U:=U) (n:=R) b
      (fun _ _ _ => (area_room _ _).1.trans (area_fare ..)) 1 ?_
      Paid.input.fst.fst.fst.fst.snd.fst.fst z ?_
    · intro i
      simp only [T,g,Nat.cast_one,one_mul]
      exact fares _ _ _ (t i).blocks
    let r := fun k : Tick R => ((y k.1,k.2.val),encode (s₁ k.1 k.2.val))
    let x' := fun k : Tick R => (((y k.1).1,k.2.val),s₁ k.1 k.2.val)
    have d := Paid.input (F:=F) (a:=r) (T:=fun k => U k.1 k.2.val)
    exact ((d.fst.fst.fst.pair d.fst.snd).pair d.snd).seq (paid_leg x'
      (fun k => t k.1) (fun k => q k.1 _ k.2.isLt))
  exact p.seq a

end NR15.Small.Screen.Dual.Forecast.Sprint
