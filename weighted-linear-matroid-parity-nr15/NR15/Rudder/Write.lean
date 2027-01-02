import NR15.Rudder.Act

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rudder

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


theorem oriented (v : Log.Pair F) (e : Bool) :
    Review.Sizes (v.1.1*1) (v.2.1*1) (orient e v) := by
  cases e <;> constructor <;> simp [orient,Log.blank,Log.empty]

theorem paid_act (b : Budget S) (n : Paid F z n₀ S) (d : Paid F z d₀ S)
    (y : Paid F z q S) (r : Paid F z e S) (w : Paid F z u S)
    (r₀ : ∀ i, Transmit.charge (n₀ i) (d₀ i) (q i).2.1 (q i).1.1 1 ≤ S i) :
    Paid F z (fun i => act (n₀ i) (d₀ i) (e i) (q i) (u i)) S := by
  have g : Fixed F (fun x : A => ident F) := by
    unfold ident
    wireStep
  have a : Fixed F (fun x : Bool × Log.Pair F => orient x.1 x.2) := by
    unfold orient Log.blank Log.empty
    wireStep
  exact Transmit.pay_revise b n d (g.paid z b) ((r.pair y).thenFixed a b) w
    (fun i => oriented (q i) (e i)) r₀


end NR15.Rudder
