import NR15.Cascade.Inputs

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

theorem paid_marked (w : 0 < δ) (r : fit₁) (y : fits e) (u : ι → Grid F × Grid F) :
    Paid F (fun i => (d₁ i,e i,u i)) (fun i => marked (d₁ i) (e i) (u i)) S := by
  have x := Paid.input (F:=F) (a:=fun i => (d₁ i,e i,u i)) (T:=S)
  exact (x.fst.fst.pair x.snd).seq
    ((Hull.paid w (fun i => (y i).permit) e u).mono (fun i => (r i).bill))

theorem paid_direct (w : 0 < δ) (r : fit₁) (y : fits e) (u : ι → Grid F × Grid F) :
    Paid F (fun i => (d₁ i,e i,u i)) (fun i => Rudder.direct (ship (d₁ i) (e i) false) (u i)) S := by
  let A := fun i => (d₁ i,e i,u i)
  have v (i) := (r i).base (y i).permit w
  have b : Budget S := fun i => ((y i).permit.budget w.le).trans (v i)
  have t : Fixed F (fun x : Data F × Bool × Grid F × Grid F =>
      (ship x.1 x.2.1 false,x.2.2)) := by unfold ship;wireStep
  refine (t.paid A b).seq ((Rudder.paid_direct (u:=u) y w.le).grow 2 ?_)
  intro i
  rw [Nat.cast_ofNat,two_mul]
  exact add_le_add (v i) (r i).out


end NR15.Cascade
