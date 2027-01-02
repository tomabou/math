import NR15.Flag.LaceFee
/-! The complete callable block, including the side program,
the shear and flag traversals, and the two overlays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Lace
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Aux.Sluice NR15.Flag.Aux.Crossing
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t r h : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {d : Mem (Event F)}

variable {X : ι → Source F} {O N R U A B V : ι → ℕ} {D : ι → Mem (Event F)}
    (e : ∀ i, Bill (X i).1 (D i) (O i) δ (N i) (R i) (U i) (A i) (B i) (V i) (T i))
    (pos : 0 < δ)
    (area : ∀ i, ((cols (X i).1.1).1:ℝ)*(X i).2.1.1 ≤ T i)
include e pos area

theorem priced : Paid F X (finalGrid ∘ X) T := by
  have k := fun i => (e i).adequate
  have b : Budget T := fun i => (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (k i)
  have u : ∀ i, (depth (X i).1.1:ℝ) ≤ T i :=
    fun i => (le_add_of_nonneg_left zero_le_one).trans (k i)
  let W := Paid.input (F:=F) (a:=X) (T:=T)
  have p : Paid F X (page ∘ X) T :=
    W.pair (W.fst.fst.seq (Crossing.paid_run (X:=Prod.fst ∘ X) e pos))
  have a := p.seq (pay_setup b area)
  have y := (show Fixed F (fun x : Source F => depth x.1.1) by circuit)
  have l := y.payTab (show Fixed F (fun x : Source F => frame x.1 0) by circuit)
    (show Fixed F (fun x : Source F × ℕ => frame x.1.1 x.2) by circuit) X b u
  have t : Paid F X (make ∘ page ∘ X) T := ((y.paid X b).pair l).pair
    ((W.fst.seq ((show Fixed F (config (F:=F)) by circuit).paid _ b)).pair
      (W.fst.fst.snd.fst.snd.snd.pair a))
  have y₀ := Rotor.paid_result (A:=make ∘ page ∘ X) (P:=A) (Q:=B) pos
    (fun i => (e i).sound) (fun i => (e i).sized)
    (fun i => (e i).probe) (fun i => (e i).heavy)
    (fun i => (Pulse.owed (s:=tape (X i).1) (fun _ m => Crossing.projected (e i).map m) _ _ _).trans (e i).owed)
  have r : Paid F X (result ∘ X) T := t.seq (y₀.mono (fun i => (e i).arms))
  have f (i : ι) : ((cols (X i).1.1).1:ℝ)*(rows (X i).1.1).1 ≤ T i ∧
      ((cols (X i).1.1).1:ℝ) ≤ T i := by
    have h := (e i).grid pos
    simp only [Nat.cast_add,Nat.cast_ofNat] at h
    constructor
    · apply le_trans _ h
      rw [mul_comm]
      gcongr <;> linarith [Nat.cast_nonneg (α:=ℝ) (depth (X i).1.1)]
    apply le_trans _ h
    have v := Nat.cast_nonneg (α:=ℝ) (depth (X i).1.1)
    have w := Nat.cast_nonneg (α:=ℝ) (rows (X i).1.1).1
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (by linarith))
    linarith
  exact (p.pair ((p.pair r).seq (pay_merged b (fun i => (f i).1)))).seq
    (pay_reset b (fun i => (f i).2))

end NR15.Flag.Aux.Lace

