import NR53.WideLabShortCompute
import NR53.WideLabSurveyEligible
import NR53.WideLabSurveySize

/-! The archived answers and sparse directory share the same physical pass. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F]
namespace Wave
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

section
open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
variable {J : Type*} {T : J → ℝ} {δ : ℝ}
variable (a : J → Wave F) (S : J → Mem (Pile F)) (L : J → ℕ)
  (Y : ∀ i, List (Fin (a i).width))
  (g : ∀ i, Eligible (a i) (S i) (L i) (Y i))
  (b₀ : Budget T) (w₀ : ∀ i, ((a i).width:ℝ) ≤ T i)
  (m : ∀ i, ((a i).height:ℝ)*(a i).width ≤ T i)
  (e : 0 < δ) (d : J → ℕ)
  (row : ∀ i, Shallow (a i).operand (d i))
  (ar : ∀ i, Grants δ (a i).operand (Y i).length (d i) (L i) (T i))

include g b₀ w₀ m e row ar

theorem short_archive :
    Paid F (fun i => (a i).inHand (S i))
      (fun i => ((a i).job.refreshed,(a i).notes,(a i).mapAt)) T := by
  let v := fun i => (a i).bareWave
  let z := fun i => (a i).operand
  have room : ∀ i, Capacity (v i) := fun i =>
    ⟨(g i).sized.old,(g i).sized.room,(g i).sized.same,(g i).sized.rows⟩
  have r : Paid F (fun i => (a i).inHand (S i)) (fun i => (thin (z i),S i)) T :=
    (Paid.input.fst.fst.fst.fst.snd.fst.pair
      (Paid.input.fst.seq (paid_job v b₀ w₀ room m))).pair Paid.input.snd
  exact r.seq (short_piles e z Y (fun i => (g i).valid) S d L
    (fun i => (g i).uses) (fun i => (g i).bounded) row ar)

theorem short_answer
    (fl : Paid F (fun i => (a i).flipArg) (fun i => Flip.run (a i).flipArg) T) :
    Paid F (fun i => (a i).inHand (S i))
      (fun i => ((a i).answer,(a i).notes,(a i).mapAt)) T := by
  have r := short_archive a S L Y g b₀ w₀ m e d row ar
  exact (paid_sheet a b₀ w₀ (fun i => (g i).sized) m Paid.input.fst fl r.fst).pair r.snd

end

/-! Use thin rectangular pivots for exchanges with small support. -/
section

theorem Ready.pivots (d : Ready x r c root ρ π p s P₀ A₀ A Δ W)
    (f : Exactly Δ c.zone Z) (u : (Z++W).Nodup) :
    (Flip.build x.flipArg).2.1.1 = Z.length + W.length := by
  have a := (enumerate_spec x.flips x.width).named (P:=(Z++W).toFinset)
    (fun i => by rw [List.mem_toFinset]; exact (d.marked f i).symm)
    (List.toFinset_card_of_nodup u)
  exact a.1.trans (List.length_append ..)

open Elim

open Refill Phys Postorder.Split Pages.Compressed Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)} {D : ℕ}
variable {J : Type*} {T : J → ℝ} {δ : ℝ}
variable (a : J → Wave F) (S : J → Mem (Pile F)) (L : J → ℕ)
  (Y : ∀ i, List (Fin (a i).width))
  (g : ∀ i, Eligible (a i) (S i) (L i) (Y i))
  (b₀ : Budget T) (w₀ : ∀ i, ((a i).width:ℝ) ≤ T i)
  (m : ∀ i, ((a i).height:ℝ)*(a i).width ≤ T i)
  (e : 0 < δ) (d : J → ℕ)
  (row : ∀ i, Shallow (a i).operand (d i))
  (ar : ∀ i, Grants δ (a i).operand (Y i).length (d i) (L i) (T i))
include g b₀ w₀ m e row ar

theorem short_thin
    (r₀ : ∀ i, narrowTime (2+δ) (a i).height (Flip.build (a i).flipArg).2.1.1
      (a i).width ≤ T i) :
    Paid F (fun i => (a i).inHand (S i))
      (fun i => ((a i).answer,(a i).notes,(a i).mapAt)) T := by
  have p := square_product F δ e
  rw [show (9/4+δ:ℝ) = (2+δ)+1/4 by ring] at p
  exact short_answer a S L Y g b₀ w₀ m e d row ar
    (Flip.paid_thin _ b₀ (fun i => (g i).sized.room) w₀ p (thin_product F δ e)
      (by linarith) r₀)

end

end Wave

end NR53.Branched.UpperFile
