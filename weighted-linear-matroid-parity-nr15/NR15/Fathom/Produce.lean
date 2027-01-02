import NR15.Fathom.Prices

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Fathom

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


theorem pay_borders (v : ∀ i, Pays (n₀ i) (N₀ i) (h₀ i) (f i) (a i)) :
    Paid F (fun i => (((n₀ i,scale i),f i),a i))
      (fun i => borders (n₀ i) (scale i) (f i) (a i)) (fun i => allowance (N₀ i) (h₀ i)) := by
  let A := fun i => (((n₀ i,scale i),f i),a i)
  let T := fun i => allowance (N₀ i) (h₀ i)
  let U := fun i => coin (N₀ i)
  let L := fun i => (a i).1
  have b : Budget T := fun _ => Pays.budget ..
  have q : Budget U := fun _ => coin_pos _
  have z := pay_border (fun j : Tick L => (A j.1,j.2.val)) (N₀:=fun j => N₀ j.1) (fun j => (v j.1).width) (fun j => (v j.1).len)
  have w := Paid.input (F:=F) (a:=A) (T:=T)
  unfold borders
  exact Paid.tabulate (base:=fun _ => 0) (a:=A) (n:=L) (f:=fun i => border (n₀ i) (scale i) (f i) (a i))
    b q 1 (fun i => by simpa [U,L,T] using (v i).outer)
    w.snd.fst ((Fixed.num 0).paid A b) z

theorem pay_ranges (v : ∀ i, Pays (n₀ i) (N₀ i) (h₀ i) (f i) (a i)) (p : ι → Mem ℕ) :
    Paid F (fun i => (n₀ i, f i, a i, p i))
      (fun i => Observed.ranges (n₀ i) (f i) (a i) (p i)) (fun i => allowance (N₀ i) (h₀ i)) := by
  let A := fun i => (n₀ i, f i, a i, p i)
  let T := fun i => allowance (N₀ i) (h₀ i)
  have t : Budget T := fun _ => Pays.budget ..
  have h := Paid.input (F:=F) (a:=A) (T:=T)
  have u := h.fst.seq (Fixed.var.payTab (Fixed.num 0) Fixed.right n₀ t (fun i => (v i).width_fee))
  let fn : ((ℕ × Replace.Packet F) × Mem ℕ) → Branched.Shrink F := fun x : (ℕ × Replace.Packet F) × Mem ℕ =>
    (((x.1.1,0),x.2,x.2),((x.1.1,fun _ => false,fun _ _ => 0),fun _ => 0),x.1.2)
  have b : Fixed F fn := by unfold fn;wireStep
  have r := ((h.fst.pair h.snd.fst).pair u).thenFixed b t
  exact (r.pair h.snd.snd).seq ((Fast.paid_spans _).mono (fun i => (v i).range_cost))


end NR15.Fathom
