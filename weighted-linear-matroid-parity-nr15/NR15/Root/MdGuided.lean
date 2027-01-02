import NR15.Root.MdGuide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H M Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ h₀ M₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}



variable {b₀ : ι → Mem Bool} {m₀ : Mem Bool}

namespace Valid
variable (h : Valid n N H M Q m₀ κ D p₀ m)
include h

theorem allowance (d₀ : 0 ≤ δ) :
    Room n (Compact.count (index n m₀).1) (Hull.price δ N H Q) := by
  have t := h.permit.space
  have a := base_total d₀ h.permit.pos t.positive Q
  have c := a.trans (h.permit.whole d₀)
  have y := (base_total_le d₀ h.permit.pos t.positive Q).trans (h.permit.whole d₀)
  exact ⟨(base_nat t.cols).trans y,(base_nat (t.rows.trans t.cols)).trans y,
    (mul_le_mul (by exact_mod_cast t.rank) (base_nat t.cols) (by positivity)
      (by positivity)).trans c⟩

end Valid

abbrev Input (F : Type) := ((ℕ × ℕ) × Mem Bool) × (Splice.Strip F × Mem Bool) × Bool × Grid F

def request (n H : ℕ) (b : Mem Bool) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (m : Mem Bool) (e : Bool) (V : Grid F) : Input F :=
  (((n,H),b),((κ,D,p),m),e,V)

theorem paid_guided (δ₀ : 0 < δ)
    (u : ∀ i, Valid (n₀ i) (N₀ i) (h₀ i) (M₀ i) (Q₀ i) (b₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (V : ι → Grid F) :
    Paid F (fun i => request (n₀ i) (h₀ i) (b₀ i) (f i) (a i) (p i) (g i) (e i) (V i))
      (fun i => guided (n₀ i) (h₀ i) (b₀ i) (f i) (a i) (p i) (g i) (e i) (V i))
      (fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let A := fun i => request (n₀ i) (h₀ i) (b₀ i) (f i) (a i) (p i) (g i) (e i) (V i)
  let T := fun i => Hull.price δ (N₀ i) (h₀ i) (Q₀ i)
  have b : Budget T := fun i => ((u i).permit.budget δ₀.le).trans ((u i).permit.whole δ₀.le)
  have d (i) := (u i).allowance δ₀.le
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := (r.fst.fst.fst.pair r.fst.snd).seq (pay_index _ b (fun i => (d i).1))
  have t := r.fst.fst.fst.pair y
  have v := (r.fst.fst.fst.pair (y.pair r.snd.snd.snd)).seq
    (pay_spool _ b d)
  have g : Fixed F (fun x : ((ℕ × Index) × Mem Bool) × ℕ =>
    x.1.2 (entry x.1.1.2 x.2)) := by circuit
  have m := (t.pair r.snd.fst.snd).seq (Fixed.left.fst.payTab (.bit false) g _ b
    (fun i => (d i).1))
  have w := (((t.pair r.fst.fst.snd).pair (r.snd.fst.pair m)).pair
    (r.snd.snd.fst.pair v)).seq (paid δ₀ u e _)
  exact (r.fst.fst.fst.pair (y.pair w)).seq (pay_unspool _ b d)

end NR15.Root.Match
