import NR15.Cascade.Stages

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cascade

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR53.Branched NR53.Branched.Refill NR15.Spur NR15.Hull
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}
  {scale : ι → Mouth.Scale} {key : ι → Mem ℕ}

open NR15.Fathom
variable {A : Type} {z : ι → A} {x : ι → Refill.File F}
    {vs : ι → Fast.Ranges} {sel : ι → Mem Bool} {u : ι → Grid F × Grid F}
    {b₀ : ι → ℕ} {q : ι → Log.Pair F} {v : ι → Bool}

variable {l₀ : ι → ℕ}

set_option quotPrecheck false
local notation "d₁" => fun i => Cascade.data (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (scale i) (key i)
local notation "fit₁" => ∀ i, Charges δ (N₀ i) (h₀ i) (Q₀ i) (b₀ i) (S i)
local notation "fits" e₁:arg => ∀ i, Rudder.Scheduled (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i)
  (scale i) (f i) (a i) (p i) (g i) (key i) (e₁ i) (b₀ i)

local notation "big₁" => ∀ i, Spur.RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (l₀ i)
    (Cut.packed (ship (d₁ i) false true)) (fun _ => true)
local notation "large₁" => ∀ i, Spur.price δ (N₀ i) (h₀ i) (l₀ i) ≤ S i

theorem paid_forward (w : 0 < δ) (r : fit₁) (y : fits (fun _ => true)) (u : ι → Grid F × Grid F) :
    Paid F (fun i => (d₁ i,u i)) (fun i => forward (d₁ i) (u i)) S := by
  let A := fun i => (d₁ i,u i)
  have v (i) := (r i).base (y i).permit w
  have b : Budget S := fun i => ((y i).permit.budget w.le).trans (v i)
  have z := Paid.input (F:=F) (a:=A) (T:=S)
  have t : Fixed F (fun _ : Data F × Grid F × Grid F => true) := by wireStep
  have o := t.paid A b
  have c := (z.fst.pair (o.pair z.snd)).seq (paid_marked w r y u)
  exact (z.fst.pair (o.pair c)).seq (paid_direct w r y _)

theorem paid_rewind (w : 0 < δ) (r : fit₁) (y : fits (fun _ => false))
    (b₁ : big₁) (v₁ : large₁) (u : ι → Grid F × Grid F) :
    Paid F (fun i => (d₁ i,u i)) (fun i => rewind (d₁ i) (u i)) S := by
  let A := fun i => (d₁ i,u i)
  have v (i) := (r i).base (y i).permit w
  have b : Budget S := fun i => ((y i).permit.budget w.le).trans (v i)
  have z := Paid.input (F:=F) (a:=A) (T:=S)
  have t : Fixed F (fun _ : Data F × Grid F × Grid F => false) := by wireStep
  have o := t.paid A b
  have c := (z.fst.pair (o.pair z.snd)).seq (paid_direct w r y u)
  have g : Fixed F (fun x : Data F => (ship x false true,x.1.1.2)) := by unfold ship;wireStep
  have a := ((z.fst.thenFixed g b).pair c).seq ((Cut.paid_reverse w (fun i => (y i).permit)
    (scale:=scale) (key:=key) b₁ _).grow (U:=S) 2 (fun i => by
      rw [Nat.cast_ofNat,two_mul]
      exact add_le_add (v i) (v₁ i)))
  exact (z.fst.pair (o.pair a)).seq (paid_marked w r y _)


end NR15.Cascade
