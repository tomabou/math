import NR15.Cut.Read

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

theorem packed_paid (v : ∀ i, Pays (n₀ i) (N₀ i) (h₀ i) (f i) (a i)) :
    Paid F (in₂) (fun i => packed (in₂ i)) (cap₂) := by
  let A := (in₂)
  let T := (cap₂)
  have b : Budget T := fun _ => Pays.budget ..
  have c := pay_ready (p:=p) (d₀:=d₀) (g:=g) (scale:=scale) (key:=key)
    (all:=fun _ => false) (high:=fun _ => true) v
  have l := fun i => Rudder.length_fee (v i)
  have r := Paid.input (F:=F) (T:=T) (a:=A)
  have q := r.snd.fst.fst.fst
  have e : Fixed F (fun x : (ℕ × Mem Bool) × ℕ => x.1.2 x.2) := by wireStep
  have o := (q.fst.pair c.snd.snd).seq (Fixed.enumerate Fixed.var.fst e _ b l)
  refine ((r.fst.fst.fst.pair q).pair o).seq (gather_paid b ?_)
  intro i
  rw [Rake.cells_count]
  exact (Nat.cast_le.mpr (Rake.cells_le ..)).trans (l i)


end NR15.Cut
