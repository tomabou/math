import NR15.Root.MdSorting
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
  {q₀ M₀ n₀ d₀ h₀ N₀ : ι → ℕ} {e : ι → Bool} {X : ι → Grid F × Grid F}

/-- The certificate is not part of the input. Only the dimension parameters
used by the rectangular products and partition are needed. -/
def Admits (n d N H M : ℕ) (κ : Replace.Packet F) :=
  ∃ _ : NeZero n, Tree n d N H M κ

def budget (δ : ℝ) (N H M : ℕ) := ((M:ℝ)*Spur.price δ N H 0)

namespace Admits
omit [NeZero n]
variable (h : Admits n d N H M κ)
include h

theorem count (δ₀ : 0 ≤ δ) (q : ℕ) :
    (κ.1:ℝ)*base N ≤ Spur.price δ N H (cap H M κ q) := by
  obtain ⟨s,v⟩ := h
  have g : (κ.1:ℝ) ≤ H * (H:ℝ) := by exact_mod_cast v.tall
  exact (mul_le_mul_of_nonneg_right g (zero_le_one.trans (one_base N))).trans
    (((v.routed q).funding δ₀).ceiling)

theorem bound : κ.1 ≤ N := by
  obtain ⟨s,v⟩ := h
  exact v.count

theorem fund (δ₀ : 0 ≤ δ) (q : ℕ) :
    1 ≤ Spur.price δ N H (cap H M κ q) := by
  obtain ⟨s,v⟩ := h
  exact ((v.routed q).funding δ₀).budget

theorem plan (q : ℕ) :
    Scale.RoutePermit n d N H M (cap H M κ q) (packet M κ q) (fun _ => true) := by
  obtain ⟨s,v⟩ := h
  exact v.routed q

theorem large (δ₀ : 0 ≤ δ) : 1 ≤ budget δ N H M := by
  obtain ⟨s,v⟩ := h
  exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr v.active)
    ((one_base N).trans (base_total_le δ₀ ((NeZero.pos n).trans_le v.cols) v.positive _))

theorem counts (e : Bool) :
    ∑ t ∈ range M, amount N H (cap H M κ (Height.pos e M t)) ≤ 3*M*amount N H 0 := by
  obtain ⟨s,v⟩ := h
  rw [Spur.rotate e (fun t => amount N H (cap H M κ t)) M]
  simp only [Spur.amount,mul_zero,add_zero]
  rw [← Finset.sum_mul,← Finset.mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  have w := v.cap_sum
  have a := Nat.le_mul_of_pos_left H v.positive
  have p : M*(H*H) + ∑ i ∈ range M, H*cap H M κ i ≤ 3*M*(H*H) := by
    nlinarith only [w,Nat.mul_le_mul_left M a]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (100000*N) p)).trans_eq (by ring)

theorem total (δ : ℝ) (e : Bool) :
    ∑ t ∈ range M, Spur.price δ N H (cap H M κ (Height.pos e M t)) ≤
      (3:ℝ)*budget δ N H M := by
  have w := adjust_mono (h.counts e) δ H
  unfold budget Spur.price
  unfold Spur.adjust at *
  rw [← Finset.mul_sum,← Nat.cast_sum]
  refine w.trans_eq ?_
  push_cast
  ring

end Admits

theorem pay_batch (δ₀ : 0 < δ)
    (z : ∀ i, Admits (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (a₀ i))
    (q₀ : ι → ℕ) (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => (((n₀ i,d₀ i),h₀ i),((a₀ i,M₀ i,q₀ i),(e i,X i))))
      (fun i => batch (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (q₀ i) (e i) (X i))
      (fun i => Spur.price δ (N₀ i) (h₀ i) (cap (h₀ i) (M₀ i) (a₀ i) (q₀ i))) := by
  let T := fun i => Spur.price δ (N₀ i) (h₀ i) (cap (h₀ i) (M₀ i) (a₀ i) (q₀ i))
  let A := fun i => (((n₀ i,d₀ i),h₀ i),((a₀ i,M₀ i,q₀ i),(e i,X i)))
  have q : Budget T := fun i => (z i).fund δ₀.le _
  have r := Paid.input (F:=F) (a:=A) (T:=T)
  have y := r.snd.fst.seq (pay_packet q (fun i => (z i).bound)
    (fun i => (z i).count δ₀.le _))
  let J := ((ℕ × ℕ) × ℕ) × ((Replace.Packet F × ℕ × ℕ) × Bool × Grid F × Grid F)
  have u : Fixed F (fun _ : J => (fun _ : ℕ => true)) := (Fixed.bit true).empty
  exact ((r.fst.pair (y.pair (u.paid A q))).pair r.snd.snd).seq
    (Scale.paid_engine δ₀ (fun i => (z i).plan (q₀ i)) e X)

abbrev Input (F : Type) := ((ℕ × ℕ) × ℕ) × (Replace.Packet F × ℕ) × Bool × Grid F × Grid F

def pack (n d H M : ℕ) (κ : Replace.Packet F) (e : Bool) (X : Grid F × Grid F) : Input F :=
  (((n,d),H),(κ,M),e,X)

theorem paid (δ₀ : 0 < δ)
    (z : ∀ i, Admits (n₀ i) (d₀ i) (N₀ i) (h₀ i) (M₀ i) (a₀ i))
    (e : ι → Bool) (X : ι → Grid F × Grid F) :
    Paid F (fun i => pack (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i))
      (fun i => evaluate (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i))
      (fun i => budget δ (N₀ i) (h₀ i) (M₀ i)) := by
  let A := fun i => pack (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (e i) (X i)
  let T := fun i => budget δ (N₀ i) (h₀ i) (M₀ i)
  let p := fun i t => Height.pos (e i) (M₀ i) t
  let U := fun i t => Spur.price δ (N₀ i) (h₀ i)
    (cap (h₀ i) (M₀ i) (a₀ i) (p i t))
  let s := fun i => scan (X i) fun t => batch (n₀ i) (d₀ i) (h₀ i) (M₀ i) (a₀ i) (p i t) (e i)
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
    (pay_batch (ι:=Tick M₀) δ₀ (fun i => z i.1) (fun i => p i.1 i.2.val)
      (fun i => e i.1) (fun i => s i.1 i.2.val))

end NR15.Root.Perch
