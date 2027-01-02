import NR15.Cut.Copy
import NR15.Cut.Reverse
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

set_option quotPrecheck false
local notation "in₂" => fun i => setup (n₀ i) (d₀ i) (scale i) (f i) (a i) (p i) (g i) (key i) false true
local notation "cap₂" => fun i => Fathom.allowance (N₀ i) (h₀ i)
local notation "size₂" => fun i => Spur.price δ (N₀ i) (h₀ i) (b₀ i)
local notation "work₂" => fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i) + (size₂) i

theorem paid_reverse (w : 0 < δ)
    (v : ∀ i, Hull.Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (j : ∀ i, Spur.RoutePermit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (b₀ i)
      (packed (in₂ i)) (fun _ => true)) (u : ι → Grid F × Grid F) :
    Paid F (fun i => ((in₂ i,h₀ i),u i)) (fun i => Cut.reverse (in₂ i) (h₀ i) (u i))
      (work₂) := by
  let T := (work₂)
  let Y := fun i => ((in₂ i,h₀ i),u i)
  have d : ∀ i, (size₂ i) ≤ T i := fun i => le_add_of_nonneg_left
    (zero_le_one.trans ((v i).budget w.le))
  have l : Budget (size₂) := fun i => ((j i).funding w.le).budget
  have z : Budget T := fun i => (l i).trans (d i)
  have e := Paid.input (F:=F) (a:=Y) (T:=T)
  have g := packed_paid (key:=key) (scale:=scale) (p:=p) (g:=g) (d₀:=d₀)
    (fun i => Pays.start (v i))
  have o := e.fst.fst.seq (g.grow (U:=T) 6 (fun i => (Pays.reduced (v i) w.le).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one.trans (l i))) (by positivity))))
  have x : Fixed F (fun _ : (Ship F × ℕ) × Grid F × Grid F => (fun _ : ℕ => true)) := by wireStep
  have t : Fixed F (fun _ : (Ship F × ℕ) × Grid F × Grid F => false) := by wireStep
  have k := ((e.fst.fst.fst.fst.pair e.fst.snd).pair (o.pair (x.paid _ z))).pair
    ((t.paid _ z).pair e.snd)
  exact k.seq ((Spur.paid_engine w j (fun _ => false) u).mono d)


end NR15.Cut
