import NR53.WagtailChargeOutput
import NR53.WideLabTrailBlocks
import NR53.StackRunRanges

/-! Both routes produce the same physical tape using the same translated input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}
open Crop

section
open Refill Contacts.Remap Contacts.Remap.Runs.Short

theorem paid_cooled_at {ι : Type*} {σ : ℝ} {T : ι → ℝ}
    (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ) (v : ι → Wave F) (a : ι → Addresses)
    (g : ∀ i, Runs.Short.Sound ((v i).packAt (a i)) (v i).notes (v i).mapAt)
    (r : ∀ i, Restart.reconstruction σ ((v i).packAt (a i)) (v i).notes ≤ T i) :
    Paid F (fun i => ((v i).issueAt (a i))) (fun i => ((v i).cooledAt (a i)).1) T := by
  let X : ι → Issue F := fun i => ((v i).issueAt (a i))
  have l := fun i => Restart.room_reconstruct h.le ((v i).packAt (a i)) (v i).notes
  have e := Paid.input (F:=F) (a:=X) (T:=T)
  have t := (pay_tape X g).mono (fun i => (l i).2.1.trans (r i))
  have p := (pay_blocks P h X g).mono (fun i => (l i).1.trans (r i))
  have c := ((trim_pay X).seq (Shrink.pay_table _)).mono (fun i => (l i).2.2.1.trans (r i))
  exact (e.fst.fst.fst.snd.pair (c.pair t)).pair p

theorem short_cooled_at {ι : Type*} {σ : ℝ} {T : ι → ℝ}
    (P : ProductSpec F σ (fun n b => b ≤ n)) (h : 2 < σ) (v : ι → Wave F) (a : ι → Addresses)
    (g : ∀ i, Runs.Short.Sound ((v i).packAt (a i)) (v i).notes (v i).mapAt)
    (r : ∀ i, Trail.Legal (Runs.fold ((v i).packAt (a i)).order (v i).notes))
    (t : ∀ i, tapeTime ((v i).packAt (a i)) (v i).notes ≤ T i)
    (c : ∀ i, Trail.cost σ (Runs.fold ((v i).packAt (a i)).order (v i).notes) ≤ T i) :
    Paid F (fun i => ((v i).issueAt (a i))) (fun i => ((v i).cooledAt (a i)).1) T := by
  let X : ι → Issue F := fun i => ((v i).issueAt (a i))
  have e := Paid.input (F:=F) (a:=X) (T:=T)
  have m := (pay_tape X g).mono t
  have p := light_blocks P h X g r t c
  have a := ((trim_pay X).seq (Shrink.pay_table _)).mono
    (fun i => (trim_bound ((v i).packAt (a i)) (v i).notes).trans
      ((Trail.area_cost σ _).trans (c i)))
  exact (e.fst.fst.fst.snd.pair (a.pair m)).pair p

end

/-! Compose the inspection, reindexing, sparse stack directory and the new table. All output data are charged. -/
section
open Refill Phys Contacts.Remap Contacts.Remap.Runs.Short

theorem paid_forward {ι : Type*} {T : ι → ℝ} (a : ι → Wave F) (M : ι → Mem (Pile F))
    (z : ι → Restart.Labels) (len : ι → Mem ℕ) (b₀ : Budget T)
    (n : ∀ i, (((a i).updateAt (z i)).1.1:ℝ) ≤ T i)
    (r : ∀ i, Restart.linear (z i) ≤ T i)
    (p : Paid F (fun i => (a i).inHand (M i))
        (fun i => ((a i).answer,(a i).notes,(a i).mapAt)) T)
    (u : Paid F (fun i => (a i).issueAt ((a i).updateAt (z i)))
      (fun i => ((a i).cooledAt ((a i).updateAt (z i))).1) T)
    (t : ∀ i, tapeTime ((a i).packAt ((a i).updateAt (z i))) (a i).notes ≤ T i) :
    Paid F (fun i => (a i).loaded (M i) (z i) (len i))
      (fun i => (a i).forward (z i) (len i)) T := by
  let α := fun i => (a i).updateAt (z i)
  have w := Paid.input (F:=F) (a:=fun i => (a i).loaded (M i) (z i) (len i)) (T:=T)
  have h := w.fst.seq p
  let rq : ι → Restart.Request F := fun i => (z i,(a i).answer.1)
  have c := (w.snd.fst.pair h.fst.fst).seq ((Restart.pay_copy rq).mono r)
  have d := c.fst.fst
  have s := c.fst.pair h.snd
  have keys := (d.pair (h.fst.snd.fst.pair w.fst.fst.snd.fst.snd)).seq
    (rekey_cost a α b₀ n)
  have out := (s.seq u).pair keys.fst
  have spans := s.seq ((Fast.paid_spans (fun i => (a i).issueAt (α i))).mono t)
  have l := (d.pair w.snd.snd).seq (lengths_cost α len b₀ n)
  exact (h.fst.pair d).pair (((out.pair spans).pair c.snd).pair (keys.snd.pair l))

end

end NR53.Branched.UpperFile.Wave
