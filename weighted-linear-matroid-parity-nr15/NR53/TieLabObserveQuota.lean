import NR53.TieLabObserveZero
import NR53.QuotaExtract

/-! A single passage from terminal information to the fully normalized next packet. This includes every fee and every change of leaf coordinates. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}

def bill (δ : ℝ) (n a : ℕ) (z : Cabinet F) :=
  readerFee (Roll.layer z) + n +
    (Reduce.pack n (record (Uncut.thin z))).1 + price δ n a z (stack n z)

def result (n : ℕ) (z : Cabinet F) := next n (stack n z)

theorem pay (h : 0 < δ) (u : ∀ i, Source (n₀ i) (a₀ i) (Z i))
    (s : ∀ i, Allowed (n₀ i) (a₀ i) (Z i) (stack (n₀ i) (Z i))) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => result (n₀ i) (Z i))
      (fun i => bill δ (n₀ i) (a₀ i) (Z i)) := by
  let T := fun i => bill δ (n₀ i) (a₀ i) (Z i)
  let w := fun i => stack (n₀ i) (Z i)
  have r (i) : 1 ≤ price δ (n₀ i) (a₀ i) (Z i) (w i) := price_min ..
  have d (i) : readerFee (Roll.layer (Z i)) ≤ T i :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_right (zero_le_one.trans (r i))))
  have v (i) : 0 ≤ readerFee (Roll.layer (Z i)) := Nat.cast_nonneg _
  have n (i) : (n₀ i:ℝ) ≤ T i := le_trans (le_add_of_nonneg_left (v i))
    (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (le_add_of_nonneg_right (zero_le_one.trans (r i))))
  have m (i) : ((Reduce.pack (n₀ i) (record (Uncut.thin (Z i)))).1:ℝ) ≤ T i :=
    le_trans (le_add_of_nonneg_left (add_nonneg (v i) (Nat.cast_nonneg _)))
      (le_add_of_nonneg_right (zero_le_one.trans (r i)))
  have c (i) : price δ (n₀ i) (a₀ i) (Z i) (w i) ≤ T i :=
    le_add_of_nonneg_left (add_nonneg (add_nonneg (v i) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have b : Budget T := fun i => (r i).trans (c i)
  have p := Paid.input (F:=F) (a:=fun i => Uncut.thin (Z i)) (T:=T)
  have k := p.fst.fst.fst.fst.fst.congr (fun i => (u i).size)
  exact ((k.fst.pair (k.snd.pair (paid_trim u b d n m))).pair p.snd).seq
    (paid_next s h b n c)

/-! Discarding every two-axis node leaves no more records than compression to six frames. Thus even a long local move leaves a linear number of persistent records. -/
section
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}

theorem broad_bound (xs : List (Slip F (Fin n))) :
    (broad xs).length ≤ (Fold.short xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [Fold.short]
    cases t : Fold.short xs with
    | nil =>
      rw [t] at ih
      simp only [broad,List.filter_cons,List.length_nil,Fold.spliceTwo,List.length_cons] at *
      split <;> first | exact Nat.succ_le_succ ih | exact Nat.le_succ_of_le ih
    | cons b ys =>
      rw [t] at ih
      rw [Fold.spliceTwo]
      split
      next e =>
        have g : tiny a = true := decide_eq_true ⟨_,_,e.2.2.1⟩
        have l := e.1
        rw [List.length_append,List.length_drop,
          show (Fold.rewriteTwo a b (ys.take 5)).length = 6 from rfl]
        rw [show broad (a::xs) = broad xs by simp [broad,g]]
        rw [List.length_cons] at ih
        omega
      simp only [broad,List.filter_cons,List.length_cons] at ih ⊢
      split <;> first | exact Nat.succ_le_succ ih | exact Nat.le_succ_of_le ih

theorem trace_bound (t : Reduce.Peel.Trace n κ κ') :
    κ'.1 ≤ (Reduce.Duo.pass n κ).1 := by
  obtain ⟨xs,e,h⟩ := t
  rw [h.1,(Reduce.Duo.pass_ok e).1]
  exact broad_bound _

theorem compact_limit (s : Stacked A z P₀)
    (m : Uncut J root (piles n z) (Wedge.home A) B.B C M)
    (t : ∀ i, TrueDepth (piles n z i)) (o : Bands.Ordered n z) :
    (Reduce.Duo.pass n (record (Uncut.thin z))).1 ≤ 10*n := by
  let p := evalAt n z.1.1.1.2
  let s₀ := Front.paint n z.1.1
  let h := piles n z
  let g := Wedge.home A
  let Y := centers g Set.univ
  let T := fun k => P₀ (A.ofAxis k)
  have q : Roll.Shows (Roll.layer z) s₀ p h g := by
    refine ⟨s.root.data.length,?_,s.root.data.hub,fun _ => rfl,fun _ => Pile.Same.refl _⟩
    intro i
    simp [s₀,Front.paint,side,small,Roll.layer]
    rfl
  have v (k) (r : k ∈ Y) : Shelf s₀ p h k (part g k) (T k) := by
    rw [segment _ r.2]
    have z₀ := s.saved (A.ofAxis k)
    rw [show A.hub (A.ofAxis k) = k from r.2] at z₀
    exact z₀
  rw [show record (Uncut.thin z) = Collect.extract (Roll.layer z) from
    strip_extract (Roll.layer z)]
  refine Collect.compact_count (T:=T) (L:=Set.univ)
    (γ:=side (small n z.1.1.1.1.1.2)) m.chart t
    (fun _ => Iff.rfl) (fun _ a => (a trivial).elim) q v ?_
  intro k r
  rw [segment _ r.2]
  have a := (Bands.neat s.root.data).mp o (A.ofAxis k)
  rw [show A.hub (A.ofAxis k) = k from r.2] at a
  exact a

theorem length (n : ℕ) (w : Reduce.Peel.State F) : (next n w).1.1 = w.1.1 := rfl

theorem stack_limit [NeZero n] (out : Outbook τ q a K W P color (Uncut.thin z)) :
    (result n z).1.1 ≤ (Reduce.Duo.pass n (record (Uncut.thin z))).1 := by
  obtain ⟨β,D,M,h⟩ := out
  obtain ⟨L,w⟩ := h.book
  obtain ⟨γ,f⟩ := Gauge.trimmed w (Refill.odd _ _)
    (fees:=padAxes (leafPrice n (Uncut.thin z)) 0) (fun i => (pad_axis _ _ i).symm) h.toll
  rw [result,length,stack,Gauge.fresh]
  exact trace_bound f.trace

theorem next_count [NeZero n] (e : Uncut.Completed J root z ans)
    (out : Outbook τ q a K W P color (Uncut.thin (conclude z))) :
    (result n (conclude z)).1.1 ≤ 10*n := by
  obtain ⟨_,_,_,_,_,_,_,_,s,m,_⟩ := e.table
  exact (stack_limit (z:=conclude z) out).trans (compact_limit (z:=conclude z) s m e.height e.ordered)

end

end NR53.Repair.Actual.Observed
