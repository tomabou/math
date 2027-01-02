import NR15.Cut.Packet
import NR15.Rudder.Flow
import NR15.Tier.LrFinal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Cut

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

variable {L : ι → Ids}


abbrev Buffer (F : Type) := (ℕ × Replace.Packet F) × Ids
theorem gather_paid (b : Budget S) (h : ∀ i, ((L i).1:ℝ) ≤ S i) :
    Paid F (fun i => ((n₀ i, f i),L i)) (fun i => Cut.gather (n₀ i) (f i) (L i)) S := by
  let R := Buffer F
  have c : Fixed F (fun x : R => x.2.1) := by wireStep
  have a : Fixed F (fun x : R => ((0,fun _ => 0,0,0,fun _ => false) : Replace.Directive)) :=
    by wireStep
  have t : Fixed F (fun x : R × ℕ => x.1.1.2.2.1.2 (x.1.2.2 x.2)) := by wireStep
  have e : Fixed F (fun x : R => fun _ : ℕ => (0:F)) := by wireStep
  have u : Fixed F (fun x : R × ℕ => x.1.1.2.2.2 (x.1.2.2 x.2)) := by wireStep
  exact Paid.input.snd.fst.pair ((Paid.input.fst.fst.pair (c.payTab a t _ b h)).pair
    (c.payTab e u _ b h))

def packed (x : Ship F) :=
  Cut.gather x.1.1.1 x.2.1.1.1 (enumerate (ready x).2.2 x.2.1.1.1.1)


end NR15.Cut
