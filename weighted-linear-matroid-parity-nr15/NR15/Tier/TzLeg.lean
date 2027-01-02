import NR15.Tier.TzFare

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

abbrev Station (F : Type) := (Paper F × ℕ) × Camp F

theorem paid_leg (x : ι → Station F)
    (t : ∀ i, Extent (n₀ i) (a₀ i) (x i).1.1.1.1.1)
    (h : ∀ i, Leg (n₀ i) (a₀ i) (x i).1.1 (x i).1.2 (x i).2 (v₀ i) (b₀ i)) :
    Paid F (fun i => ((x i).1,encode (x i).2)) (fun i => encode (v₀ i))
      (fun i => fare (n₀ i) (a₀ i) (b₀ i)) := by
  let T := fun i => fare (n₀ i) (a₀ i) (b₀ i)
  have b : Budget T := fun _ => (area_room _ _).1.trans (area_fare ..)
  have l (i) : (n₀ i:ℝ) ≤ T i := (area_room _ _).2.1.trans (area_fare ..)
  let p : ι → Handle F := fun i => ((x i).1.1.1,(x i).1.2)
  let y := fun i => (x i).2.1.1
  let lib := fun i => (x i).2.2
  have s (i) : (p i).file.width = n₀ i := (t i).width
  have w (i) : (y i).1 = (n₀ i,a₀ i) := (h i).size
  have e (i) : (y i).trials.1 ≤ 2*(4*a₀ i+2) :=
    (h i).count.trans_le (by rw [two_mul];exact Nat.add_le_add (t i).blocks (t i).blocks)
  have r := Paid.input (F:=F) (a:=fun i => ((x i).1,encode (x i).2)) (T:=T)
  have a := r.fst.fst.fst.pair r.fst.snd
  have m := a.seq (paid_draw p b (fun i => by rw [s];exact l i))
  have d := a.seq (pay_hint p b (fun i => by rw [s];exact l i))
  have g := (r.snd.fst.pair m).seq ((paid_engage _).mono
    (fun i => (holds (wipe (y i)) _ (w i) _).trans (levy_fare ..)))
  have pack : Fixed F (fun u : Vault.Library F × Dual.View F => Vault.pack u.1 u.2) := by circuit
  have start := ((r.snd.snd.snd.pair g).seq (pack.paid _ b)).pair d
  choose j v u q using fun i => (h i).steps
  have f := start.seq ((March.paid_trace _ _ _ u).mono (fun i =>
    expense_fare (y i) (draw (p i)) (w i) (e i) (b₀ i) (lib i) (h i).width _))
  have width (i) : (cols (v i).1.1.1:ℝ) ≤ T i := by
    have b := (h i).endpoint
    rw [q i] at b
    change (↑((resume (v i)).1.1):ℝ) ≤ _
    rw [show (resume (v i)).1 = (n₀ i,a₀ i) from b]
    exact l i
  exact (f.fst.seq (paid_exit j v b width)).congr
    (fun i => congrArg encode (q i).symm)

end NR15.Small.Screen.Dual.Forecast.Sprint
