import NR15.Flag.EchoArea

/-! Materialization of the masked input and of the batch
request to the script interpreter. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.Bottom.Pass.Echo
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR15.Run Finset Numerical Module
open NR15.Tier
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {T : ι → ℝ} {N R n i j k l s t v w a b c : ℕ}
    {z : Ids}



open Sight
variable {δ : ℝ} {u : Bool}

theorem paid_bank {a : ι → Input F} (b : Budget T) (l : ∀ i, (size (a i).2.1:ℝ) ≤ T i) :
    Paid F a (bank ∘ a) T := by
  have h := Paid.input (F:=F) (T:=T) (a:=a)
  have w := h.snd.fst.seq (paid_table b l)
  have f : Fixed F (fun a : Input F => D a.1) := by circuit
  have g : Fixed F (fun a : Input F => fun _ : ℕ => size a.2.1) := by circuit
  exact (f.paid a b).pair (w.pair ((g.paid a b).pair h.snd.snd))

theorem paid_down {a : ι → Input F} (b : Budget T)
    (l : ∀ i, (size (a i).2.1:ℝ) ≤ T i) (q : ∀ i, area (a i).1 ≤ T i) :
    Paid F a (down ∘ a) T := by
  have w : Fixed F (fun a : Input F => W a.1) := by circuit
  exact ((paid_bank b l).pair (w.paid a b)).seq (paid_cut b (fun i => area_covers (q i)))

variable {a : ι → Back F} (fits : ∀ i, Fits δ (a i) (T i))
include fits

theorem budget : Budget T := fun i => (floor _).trans (fits i).2.2.1

theorem paid_request : Paid F a (request ∘ a) T := by
  have b := budget fits
  have h := Paid.input (F:=F) (T:=T) (a:=a)
  have w := h.fst.seq (paid_bank b (fun i => (fits i).2.2.2.1))
  have g : Fixed F (fun z : Back F × Wave.Bank F =>
      Sight.tray z.1.1.2.1.1 z.1.1.2.1.2 z.1.1.1.2.2 z.1.1.1.1 z.1.2.1.1 z.2 z.1.2.2) :=
    by unfold Sight.tray; circuit
  have m := ((h.pair w).thenFixed g b).seq (paid_prefill b (fun i => (fits i).2.2.2.2.1))
  have d : Fixed F (fun z : Back F => D z.1.1) := by circuit
  have c : Fixed F (scene (F:=F)) := by unfold scene Patch.scene; circuit
  have s : Paid F a (fun i => Palette.series (D (a i).1.1)) T :=
    (d.paid a b).pair (d.payTab (Fixed.num 0) Fixed.var.snd a b
      (fun i => (area_covers (fits i).2.2.1).1))
  exact ((c.paid a b).pair w.snd).pair (s.pair m)

end NR15.Flag.Ordered.Bottom.Pass.Echo
