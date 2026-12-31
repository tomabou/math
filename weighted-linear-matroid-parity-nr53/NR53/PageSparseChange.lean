import NR53.PageSparsePlan
import NR53.BalanceLapse

/-! Compare a negated suffix sum against the dense prefix on intervals with a fixed pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}
open Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)}

abbrev Lists (F : Type) := Ranking F × Ids

def changeAt (M : Mem (Pile F)) (x : Job F) (i k : ℕ) :=
  -Phys.Reader.Collect.Balance.probe (M i) (suffix x.1 i k)

theorem one_change (v : ValidInput lit x U) (g : Uses x.width x.1 M)
    (i : Fin x.width) (b : k < x.count) (c : i.val ≠ (x.flags k).1) :
    changeAt M x i.val (k+1) - changeAt M x i.val k = x.1.2.2 k i.val := by
  rw [changeAt,changeAt,neg_sub_neg]
  by_cases h : (x.flags k).2.2.2.2 i.val = true
  · obtain ⟨xs,t,f⟩ := g
    have q := f i
    have u := suffix_end x.1 i.val
    rw [t.1] at u
    rw [← u] at q
    exact by_slot t.2 q (b.trans_eq t.1) h c
  obtain ⟨_,_,_,_,_,_,_,_,a,_⟩ := v.licensed
  obtain ⟨j,r,p⟩ := a.point b
  have y := p.small i h
  change rectangle x.count x.width x.1.2.2 k i.val = 0 at y
  rw [rectangle_in _ b i.isLt] at y
  rw [suffix_succ]
  rw [ite_eq_right (show ¬(x.1.2.1.2 k).2.2.2.2 i.val = true from h),add_zero,sub_self,y]

theorem interval_change (v : ValidInput lit x U) (g : Uses x.width x.1 M)
    (i : Fin x.width) (a : j ≤ k) (b : k ≤ x.count)
    (h : ∀ o, j ≤ o → o < k → i.val ≠ (x.flags o).1) :
    changeAt M x i.val k - changeAt M x i.val j = (sums x k i.val).2 - (sums x j i.val).2 := by
  induction k,a using Nat.le_induction with
  | base => simp
  | succ k r ih =>
    have q := ih (by omega) (fun o u w => h o u (by omega))
    have t := one_change v g i b (h k r (Nat.lt_succ_self _))
    rw [at_next b]
    dsimp only
    rw [← t]
    linear_combination q

/-! Use two clock samples and the entry position to measure elapsed length per direction over one section. -/
def spanOf (t : ℕ → ℤ) (a b z : ℕ) : ℤ :=
  if decide (z < b) then t b - t (max a z) else 0

theorem span_next (t : ℕ → ℤ) (z : ℕ) (l : j ≤ k) :
    spanOf t j (k+1) z = spanOf t j k z + if z ≤ k then t (k+1)-t k else 0 := by
  simp only [spanOf,decide_eq_true_eq]
  rcases lt_trichotomy z k with c|rfl|c
  · rw [ite_eq_left (by omega),ite_eq_left c,ite_eq_left c.le]
    ring
  · simp [max_eq_right l]
  simp [c.not_ge,c.not_gt,show ¬z < k+1 by omega]

theorem span_zero (t : ℕ → ℤ) (j z : ℕ) : spanOf t j j z = 0 := by
  simp only [spanOf,decide_eq_true_eq]
  split
  next e => rw [max_eq_left e.le,sub_self]
  rfl

theorem duration_sum (v : ValidInput lit x U)
    (i : Fin x.width) (p₀ : j < pages (build lit x))
    (a : start (build lit x) j ≤ k) (b : k ≤ l) (c : l ≤ stop (build lit x) j) :
    suffix x.1 i.val k = suffix x.1 i.val l +
      spanOf (readTime (storage lit x) j) k l (enter (build lit x) j i.val) := by
  induction l,b using Nat.le_induction with
  | base => rw [span_zero,add_zero]
  | succ l r ih =>
    have y : l < stop (build lit x) j := c
    have t := v.source.duration _ p₀ l (a.trans r) y
    change readTime (storage lit x) j (l+1) - readTime (storage lit x) j l = _ at t
    have q := v.source.member _ p₀ l (a.trans r) y i
    change (x.1.2.1.2 l).2.2.2.2 i.val = true ↔ enter (build lit x) j i.val ≤ l at q
    rw [ih y.le,span_next _ _ r,t,suffix_succ x.1 i.val l]
    by_cases z : enter (build lit x) j i.val ≤ l
    · rw [ite_eq_left (q.mpr z),ite_eq_left z]
      change _ + (x.flags l).2.2.2.1 + _ = _
      ring
    rw [ite_eq_right (mt q.mp z),ite_eq_right z]
    ring

def watch (v : Lists F) (j k : ℕ) :=
  readTime (v.2,v.1.1.flags,(fun _ _ => (0,0)),fun _ _ => 0) j k

def partSpan (v : Lists F) (k i : ℕ) :=
  let d := v.1.2.2
  let j := (d.2 k).1
  spanOf (watch v j) (cut d k) (cut d (k+1)) (enter v.1.2.1 j i)

theorem span_eq (v : ValidInput lit x U) (i : Fin x.width) (h : Slice (build lit x) d k) :
    suffix x.1 i.val (cut d k) = suffix x.1 i.val (cut d (k+1)) +
      partSpan ((x,build lit x,d),stops lit x) k i.val := by
  have y := h.add
  exact duration_sum v i h.page h.lower (by omega) h.upper

end Compressed
end Pages

end NR53.Postorder.Split
