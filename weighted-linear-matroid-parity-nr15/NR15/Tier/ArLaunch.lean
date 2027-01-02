import NR15.Tier.ArTable
import NR15.Tier.ArFinal
import NR15.Tier.LrFinal
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Hull
open NR53 NR53.Repair NR53.Repair.Actual.Forest Matrix Finset
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open NR15.Spur
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b l t k : ℕ} {κ : Replace.Packet F} {m : Mem Bool}
  {p₀ : Mem ℕ} {D : Postorder.Split.Table}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {f : ι → Replace.Packet F} {g : ι → Mem Bool}
  {p : ι → Mem ℕ} {a : ι → Postorder.Split.Table}
  {n₀ d₀ h₀ N₀ Q₀ k₀ q₀ t₀ : ι → ℕ} {e : ι → Bool}


theorem Permit.route (v : Permit n d N H Q κ D p₀ m) (q : ℕ) :
    Spur.RoutePermit n d N H Q (bandPacket n κ D p₀ m q) m := by
  obtain ⟨z,μ,r⟩ := v
  exact ⟨z,μ,(r.layers_ok q).engine r⟩

abbrev Deck (F : Type) := (ℕ × Replace.Packet F) × Layers × Mem ℕ

theorem pay_compact (r : ι → Deck F) (b : Budget S)
    (k : ∀ i, ((r i).2.1.1:ℝ) ≤ S i ∧ ((r i).1.1:ℝ) ≤ S i ∧
      ((r i).2.1.1:ℝ) * (r i).1.1 ≤ S i) :
    Paid F r (fun i => compact (r i).1.1 (r i).1.2 (r i).2.1 (r i).2.2) S := by
  have t := Fixed.var (F:=F) (X:=Deck F)
  have w : Fixed F (fun u : Deck F × ℕ => text u.1.1.2 u.1.2.1 u.2) := by wireStep
  have k₀ : Fixed F (fun _ : Deck F => ((0,fun _ => 0,0,0,fun _ => false):Replace.Directive)) := by
    wireStep
  have v : Fixed F (fun x : (Deck F × ℕ) × ℕ =>
      read x.1.1.1.1 x.1.1.1.2 x.1.1.2.1 x.1.1.2.2 x.1.2 x.2) := by wireStep
  have p := Paid.input (F:=F) (a:=r) (T:=S)
  have j := t.snd.fst.fst.payTab k₀ w r b (fun i => (k i).1)
  have q := t.snd.fst.fst.payRect t.fst.fst v r b k
  exact p.snd.fst.fst.pair ((p.fst.fst.pair j).pair q)

abbrev Data (F : Type) := ((ℕ × ℕ) × ℕ) × Splice.Strip F × Mem Bool
def pack (n d H : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p : Mem ℕ) (m : Mem Bool) : Data F := (((n,d),H),((κ,D,p),m))

theorem pay_band (δ₀ : 0 < δ)
    (z : ∀ i, Permit (n₀ i) (d₀ i) (N₀ i) (h₀ i) (Q₀ i) (f i) (a i) (p i) (g i))
    (e : ι → Bool) (q₀ : ι → ℕ) (U : ι → Grid F × Grid F) :
    Paid F (fun i => (pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i))
      (fun i => act (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i) (e i) (q₀ i) (U i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)) := by
  let X := fun i => (pack (n₀ i) (d₀ i) (h₀ i) (f i) (a i) (p i) (g i),q₀ i,e i,U i)
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (Q₀ i)
  let L := fun i => layers (n₀ i) (f i) (a i) (g i) (q₀ i)
  let Y := fun i => ((n₀ i,f i),L i,p i)
  have u : Budget T := fun i => (z i).budget δ₀.le
  have t := Paid.input (F:=F) (a:=X) (T:=T)
  have k := t.fst.snd.fst
  have r := t.fst.fst.fst.fst.pair k.fst
  have l := (((r.pair t.fst.snd.snd).pair k.snd.fst).pair t.snd.fst).seq (pay_layers δ₀.le z q₀)
  have h : Paid F X Y T := r.pair (l.pair k.snd.snd)
  have w (i) := (z i).route (q₀ i)
  have c := h.seq (pay_compact Y u (fun i => by
    have g := widths (w i)
    exact box_le (Nat.mul_pos g.positive g.positive)
      (z i).pos g.tall g.cols (by
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left ((base_nat le_rfl).trans (base_le _))
          (by positivity)).trans ((z i).ceiling δ₀.le))))
  exact ((t.fst.fst.pair (c.pair t.fst.snd.snd)).pair t.snd.snd).seq
    (Spur.paid_engine δ₀ w e U)

end NR15.Hull

