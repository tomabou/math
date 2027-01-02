import NR15.Root.MdSlope
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Match
open NR15.Compact NR15.Spur NR15.Filtered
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


abbrev Index := Directory × Directory

def reverse (n : ℕ) (b : Mem Bool) := tab false n fun i => !(b i)

def index (n : ℕ) (b : Mem Bool) : Index := (build b n, build (reverse n b) n)

def entry (p : Index) (t : ℕ) :=
  if t < count p.1 then row p.1 t else row p.2 (t-count p.1)

def back (p : Index) (i : ℕ) :=
  if mask p.1 i then whereIs p.1 i else count p.1 + whereIs p.2 i

structure Correct (n : ℕ) (p : Index) : Prop where
  dark : Runs p.1 n
  light : Runs p.2 n
  tone : ∀ i < n, mask p.2 i = !mask p.1 i

theorem sorted (n : ℕ) (b : Mem Bool) : Correct n (index n b) := by
  refine ⟨built b n, built (reverse n b) n,?_⟩
  intro i h
  exact tab_in false (fun j => !(b j)) h

variable {p : Index}

namespace Correct
omit [NeZero n]
variable (h : Correct n p)
include h

theorem split : count p.1 + count p.2 = n := by
  rw [h.dark.size,h.light.size,Size,Size]
  have e : ((range n).filter fun i => mask p.2 i) =
          ((range n).filter fun i => ¬mask p.1 i) := by
    ext i
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro v
    simp [h.tone i (mem_range.mp v)]
  rw [e,card_filter_add_card_filter_not,card_range]

theorem valid (a : k < n) :
    entry p k < n ∧ (mask p.1 (entry p k) = true ↔ k < count p.1) ∧ back p (entry p k) = k := by
  rw [entry]
  split
  next u =>
    have v := h.dark.valid k u
    rw [back,ite_eq_left v.2,h.dark.left k u]
    exact ⟨v.1,iff_of_true v.2 u,rfl⟩
  next u =>
    have t := h.split
    have b : k-count p.1 < count p.2 := by omega
    obtain ⟨v,y⟩ := h.light.valid _ b
    rw [h.tone _ v,Bool.not_eq_true'] at y
    simp only [back,y,Bool.false_eq_true,ite_false,h.light.left _ b]
    exact ⟨v,iff_of_false id u,by omega⟩

theorem valid' (a : k < n) : back p k < n ∧ entry p (back p k) = k := by
  have t := h.split
  rw [back]
  split
  next u =>
    have b := h.dark.right _ a u
    rw [entry,ite_eq_left b.1]
    exact ⟨by omega,b.2⟩
  next u =>
    have b := h.light.right _ a (by simp [h.tone _ a,u])
    rw [entry,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    exact ⟨by omega,b.2⟩

def renumber : Fin n ≃ Fin n where
  toFun i := ⟨_,(h.valid i.isLt).1⟩
  invFun i := ⟨_,(h.valid' i.isLt).1⟩
  left_inv i := Fin.ext (h.valid i.isLt).2.2
  right_inv i := Fin.ext (h.valid' i.isLt).2

theorem numbered (i : Fin n) : entry p i.val = (h.renumber i).val := rfl

theorem located (i : Fin n) : back p i.val = (h.renumber.symm i).val := rfl

theorem colors (i : Fin n) : mask p.1 (h.renumber i).val = rowBits n (count p.1) i :=
  Bool.eq_iff_iff.mpr ((h.valid i.isLt).2.1.trans decide_eq_true_iff.symm)

end Correct

theorem pay_index (a : ι → ℕ × Mem Bool) (h : Budget S)
    (u : ∀ i, ((a i).1 : ℝ) ≤ S i) :
    Paid F a (fun i => index (a i).1 (a i).2) S := by
  have w := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have m := Fixed.left.payTab (.bit false) ((w.fst.snd.get w.snd).neg) a h u
  have y := Paid.input (F:=F) (T:=S) (a:=a)
  exact ((y.snd.pair y.fst).seq (pay_build _ h u)).pair
    ((m.pair y.fst).seq (pay_build _ h u))

end NR15.Root.Match
