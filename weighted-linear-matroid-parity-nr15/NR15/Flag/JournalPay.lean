import NR15.Flag.JournalAction
import NR53.BranchesPaid

/-! No costs depend on a computable retirement partition. The input
contains just the local order and masks, the physical log, and the grid. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

variable {z : ι → Page F} {a : ι → Action F} {n₀ m₀ p₀ : ι → ℕ}

theorem paid_tray (b : Budget T)
    (q : ∀ i, bill (menu (z i)) ≤ T i)
    (w : ∀ i, ((z i).2.1:ℝ) ≤ T i) :
    Paid F z (tray ∘ z) T := by
  have k := (show Fixed F (menu (F:=F)) by circuit).paid z b
  have h : Paid F z (targets ∘ z) T := k.seq (paid_pick b q)
  have u := Paid.input (F:=F) (a:=z) (T:=T)
  have t : Paid F z (fun i => times (z i).2) T :=
    u.snd.fst.pair (Fixed.var.snd.fst.payTab (Fixed.num 0)
      (show Fixed F (fun y : Page F × ℕ => y.1.2.1*y.1.2.2 + y.2) by circuit) z b w)
  exact (((u.pair h).pair t).thenFixed
    (show Fixed F (fun y : (Page F × Ids) × Ids =>
      (((y.1.2,probes y.1.1.1,y.2),(0,1,allowance y.1.1.1),y.1.1.1.2.2) : Tray F)) by circuit) b)

theorem paid_request (b : Budget T)
    (q : ∀ i, bill (menu (a i).1) ≤ T i)
    (w : ∀ i, ((a i).1.2.1:ℝ) ≤ T i)
    (r : ∀ i, Merge.price (targets (a i).1).1 ≤ T i) :
    Paid F a (request ∘ a) T := by
  have u := Paid.input (F:=F) (a:=a) (T:=T)
  have t := u.fst.seq (paid_tray b q w)
  have e : Paid F a (fun i => input (a i).1) T :=
    t.seq (Replay.paid_prepare.mono r)
  exact (e.pair u.fst.fst.snd.fst.snd.snd).pair u.snd

theorem paid_perform (d : 0 < δ) (b : Budget T)
    (q : ∀ i, bill (menu (a i).1) ≤ T i)
    (w : ∀ i, ((a i).1.2.1:ℝ) ≤ T i)
    (r : ∀ i, Merge.price (targets (a i).1).1 ≤ T i)
    (v : ∀ i, wanted (a i).1 → Replay.Valid (input (a i).1) (n₀ i) (m₀ i) (p₀ i))
    (p : ∀ i, wanted (a i).1 →
      Replay.amount δ (input (a i).1) (n₀ i) (m₀ i) (p₀ i) (exponent (a i).1.1) ≤ T i) :
    Paid F a (perform ∘ a) T := by
  have h := paid_request (F:=F) b q w r
  have f : Paid F a (fun i => wanted (a i).1) T :=
    h.thenFixed (show Fixed F (fun y : Replay.Data F =>
      decide (0 < rows y.1.1.1) && decide (0 < cols y.1.1.1)) by circuit) b
  apply Paid.split b f
  · let J := {i // wanted (a i).1 = true}
    have e := Replay.paid_shift (x:=fun j : J => request (a j)) d
      (n:=fun j => n₀ j) (c:=fun j => m₀ j) (p:=fun j => p₀ j) (fun i => v i i.property)
    have y := (h.pull (Subtype.val (p:=fun i => wanted (a i).1 = true))).seq
      (e.mono (fun i => p i i.property))
    exact y.congr (fun i => (ite_eq_left i.property).symm)
  exact (Paid.input.snd.snd).congr (fun i => (ite_eq_right i.property).symm)

end NR15.Flag.Journal
