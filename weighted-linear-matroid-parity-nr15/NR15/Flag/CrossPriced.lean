import NR15.Flag.CrossBill
/-! Simultaneous traversal paid with public values only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Sluice
variable {X : ι → Packet F} {O N R U A B V : ι → ℕ} {D : ι → Mem (Event F)}
    (e : ∀ i, Bill (X i) (D i) (O i) δ (N i) (R i) (U i) (A i) (B i) (V i) (T i))
    (pos : 0 < δ)
include e pos

theorem paid_run : Paid F (Prod.fst ∘ X) (runAll ∘ Prod.fst ∘ X) T := by
  have z := fun i => (e i).grid pos
  simp only [Nat.cast_add,Nat.cast_ofNat] at z
  have a := fun i => (e i).adequate
  refine Sluice.priced (X:=Prod.fst ∘ X) ?_ ?_ ?_ ?_ ?_ ?_ ?_ pos
    (fun i => (e i).ray) (fun i => (e i).map)
    (fun i => (e i).turn) (fun i => (e i).heavy)
    (fun i => (e i).owed) (fun i => (e i).sweep)
  all_goals
    intro i
    try simp only [Function.comp_apply]
    have l := z i
    have h := a i
    have q := Nat.cast_nonneg (α:=ℝ) (rows (X i).1).1
    have p := Nat.cast_nonneg (α:=ℝ) (cols (X i).1).1
    have w := Nat.cast_nonneg (α:=ℝ) (depth (X i).1)
    nlinarith only [l,h,p,q,w,mul_nonneg q p,mul_nonneg q w,mul_nonneg w p,sq_nonneg (depth (X i).1:ℝ)]

theorem priced : Paid F X (done ∘ X) T := by
  have k := fun i => (e i).adequate
  have b : Budget T := fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (k i)
  have u : ∀ i, (depth (X i).1:ℝ) ≤ T i :=
    fun i => (le_add_of_nonneg_left zero_le_one).trans (k i)
  let W := Paid.input (F:=F) (a:=X) (T:=T)
  have a := W.fst.seq (paid_run e pos)
  have y := (show Fixed F (fun x : Packet F => depth x.1) by circuit)
  have l := y.payTab (show Fixed F (fun x : Packet F => frame x 0) by circuit)
    (show Fixed F (fun x : Packet F × ℕ => frame x.1 x.2) by circuit) X b u
  have t : Paid F X (flag ∘ X) T := ((y.paid X b).pair l).pair
    (((show Fixed F (config (F:=F)) by circuit).paid X b).pair (W.fst.snd.fst.snd.snd.pair a.snd))
  have d := Rotor.paid_result (A:=flag ∘ X) (P:=A) (Q:=B) pos
    (fun i => (e i).sound) (fun i => (e i).sized)
    (fun i => (e i).probe) (fun i => (e i).heavy)
    (fun i => (Pulse.owed (s:=tape (X i)) (fun _ m => projected (e i).map m) _ _ _).trans (e i).owed)
  exact a.fst.pair (t.seq (d.mono (fun i => (e i).arms)))

end NR15.Flag.Aux.Crossing

