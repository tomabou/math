import NR53.WideLabHiddenEntry

/-! Compute the forward program from the original hidden stack, retaining both coordinates of each inverse correction. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

open Wedge.Spin
variable {α β : Spin.Structure (Fin n)} {P₀ : FamilyOut F (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {κ : Replace.Packet F} {X : Type} [Fintype X] {τ : Reprice.Task X n}
  {π σ : Fin n → ℤ} {R : Reduce.Peel.State F}

open Repair Repair.Actual Spin.Fold
variable {W M : (Fin n → F) →ₗ[F] (Fin n → F)} {μ : Fin n → Fin n}
  {Q : Fin n → F × F} {G₀ : Matrix (Fin n) (Fin n) F}
  {board : Flip.Board F} {Y : Set (Fin n)}

open Replace.Passage

variable {N U : ℕ} {w : ι → Flip.Board F} {n₀ r₀ : ι → ℕ}
  {y₀ : ι → Cabinet F} {a₀ : ι → Tables}

variable (e : 0 < δ) (g : ∀ i, Observed.Source (n₀ i) (r₀ i) (y₀ i))
  (ok : ∀ i, Callable (n₀ i) (r₀ i) (y₀ i) (Observed.stack (n₀ i) (y₀ i)))
  (charges : ∀ i, Fuel δ (n₀ i) (r₀ i) (y₀ i) (w i) (Λ i))
include e g ok charges

theorem paid_forward :
    let M := fun i => Observed.stack (n₀ i) (y₀ i)
    Paid F (fun i => Uncut.thin (y₀ i))
      (fun i => (Replace.factor false (images (n₀ i) (r₀ i) (M i)),(M i).2.1)) Λ := by
  let M := fun i => Observed.stack (n₀ i) (y₀ i)
  have b : Budget Λ := fun i => (Reduce.Peel.area_ok (w i)).1.trans (charges i).load
  have h := Observed.paid_trim g b (fun i => (charges i).read) (fun i => (charges i).n_le)
    (fun i => (charges i).tape)
  have z := Paid.input (F:=F) (a:=fun i => Uncut.thin (y₀ i)) (T:=Λ)
  have m := z.fst.fst.fst.fst.fst.congr (fun i => (g i).size)
  have x := (m.fst.pair (m.snd.pair h)).seq
    (Observed.paid_bare n₀ r₀ M b (fun i => (charges i).n_le))
  have c := Postorder.Split.Pages.Compressed.paid_short e
    (fun i => Observed.request (n₀ i) (r₀ i) (M i)) (fun _ => [])
    (fun i => (ok i).portrait) (fun i => (Uncut.thin (y₀ i)).2)
    (fun i => Roll.depth (Roll.layer (y₀ i))) (fun i => (ok i).probes)
    (fun i => (ok i).range)
  have v := (x.pair z.snd).seq (c.mono (fun i => (charges i).join))
  exact (v.fst.seq ((Replace.paid_factor e false
    (fun i => images (n₀ i) (r₀ i) (M i))).mono (fun i => (charges i).form))).pair h.snd.fst

end Hidden
end NR53.Branched.Rescan.Period
