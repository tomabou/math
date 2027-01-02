import NR15.Roll.Unsort
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


variable {a₀ : ι → Replace.Packet F}
  {q₀ M₀ n₀ d₀ h₀ N₀ : ι → ℕ} {e : ι → Bool} {X : ι → Grid F}


def sheetIn (n b H M : ℕ) (κ : Replace.Packet F) (e : Bool) (X : Grid F) :=
  (((n,b),H),(κ,M),e,X)

theorem pay_unsortedBatch (δ₀ : 0 < δ)
    (z : ∀ i, Admits (n₀ i) 0 (N₀ i) (h₀ i) (M₀ i) (a₀ i))
    (c : ∀ i, d₀ i ≤ n₀ i) (t : ∀ i, d₀ i ≤ h₀ i*h₀ i)
    (q₀ : ι → ℕ) (e : ι → Bool) (X : ι → Grid F) :
    Paid F (fun i => (((n₀ i,d₀ i),h₀ i),((a₀ i,M₀ i,q₀ i),(e i,X i))))
      (fun i => unsortedBatch (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (q₀ i) (e i) (X i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (cap (h₀ i) (M₀ i) (a₀ i) (q₀ i))) := by
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (cap (h₀ i) (M₀ i) (a₀ i) (q₀ i))
  let A := fun i => (((n₀ i,d₀ i),h₀ i),((a₀ i,M₀ i,q₀ i),(e i,X i)))
  have q : Budget T := fun i => (z i).fund δ₀.le _
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := r.snd.fst.seq (pay_packet q (fun i => (z i).bound)
    (fun i => (z i).count δ₀.le _))
  let J := ((ℕ × ℕ) × ℕ) × ((Replace.Packet F × ℕ × ℕ) × Bool × Grid F)
  have u : Fixed F (fun _ : J => (fun _ : ℕ => true)) := (Fixed.bit true).empty
  exact ((r.fst.pair (y.pair (u.paid A q))).pair r.snd.snd).seq
    (Scale.paid_unsorted δ₀ (fun i => (z i).plan (q₀ i)) c t e X)

theorem paid_stroke (δ₀ : 0 < δ)
    (z : ∀ i, Admits (n₀ i) 0 (N₀ i) (h₀ i) (M₀ i) (a₀ i))
    (c : ∀ i, d₀ i ≤ n₀ i) (t : ∀ i, d₀ i ≤ h₀ i*h₀ i)
    (e : ι → Bool) (X : ι → Grid F) :
    Paid F (fun i => sheetIn (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i))
      (fun i => stroke (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i))
      (fun i => budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let A := fun i => sheetIn (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i)
  let T := fun i => budget δ (N₀ i) (h₀ i) (M₀ i)
  let p := fun i t => Height.pos (e i) (M₀ i) t
  let U := fun i t => Spur.price δ (N₀ i) (h₀ i)
    (cap (h₀ i) (M₀ i) (a₀ i) (p i t))
  let s := fun i => scan (X i) fun t => unsortedBatch (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (p i t) (e i)
  have h : Budget T := fun i => (z i).large δ₀.le
  refine Paid.amortized (a:=A) (n:=M₀) (s:=s) (U:=U) h
    (fun i _ _ => (z i).fund δ₀.le _) 3 (fun i => by norm_cast; exact (z i).total δ (e i))
    Paid.input.snd.fst.snd Paid.input.snd.snd.snd ?_
  let B := fun i : Tick M₀ => ((A i.1,i.2.val),s i.1 i.2.val)
  let V := fun i : Tick M₀ => U i.1 i.2.val
  have q : Budget V := fun i => (z i.1).fund δ₀.le _
  have r := Paid.input (F:=F) (a:=B) (T:=V)
  have b := r.fst.fst
  have f := b.snd.fst
  have g := b.snd.snd.fst
  have w := pay_pos g f.snd r.fst.snd q
  exact (b.fst.pair ((f.fst.pair (f.snd.pair w)).pair (g.pair r.snd))).seq
    (pay_unsortedBatch (ι:=Tick M₀) δ₀ (fun i => z i.1) (fun i => c i.1) (fun i => t i.1) (fun i => p i.1 i.2.val)
      (fun i => e i.1) (fun i => s i.1 i.2.val))


end NR15.Root.Perch
