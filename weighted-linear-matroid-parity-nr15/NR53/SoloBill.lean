import NR53.RouteVisit

/-! The actual gain of the *returned* solution controls the number
of probes, even when its chart is never assembled. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {s : ℝ} {W : Input F → ℝ}
  {I : Type*} {Z : I → ℝ}

omit [DecidableEq F] in
theorem one_count (a : Tour A B L 1 J S K T q t) : J.card+q ≤ K.card := by
  induction a with
  | done => exact le_rfl
  | @step J K H S T U d v q t near w _ tail ih =>
    have e := w.ends.2.2.1
    have h := size_le (P := 1) Nat.zero_lt_one d
    have b := w.count
    omega

omit [DecidableEq F] in
theorem before_exit (v : Valid (x,b)) (a : 0 < x.rows) (f : Service F) (L j : ℕ) :
    let z := path f x b L j
    (pairsAt x z.2.1).card ≤ (pairsAt x z.2.2).card := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    let z := path f x b L j
    change (pairsAt x (step f x b L z).2.1).card ≤ (pairsAt x (step f x b L z).2.2).card
    rw [step]
    split
    · exact ih
    obtain ⟨_,_,h,_⟩ := travelled v a f L j
    have g := f.gives _ _ a h.valid
    let y := f.run (x,z.2.1)
    change Offers _ _ z.2.1 y at g
    unfold offer
    split
    · change (pairsAt x z.2.1).card ≤ (pairsAt x y.2.2).card
      rcases g with ⟨_,e,_⟩|⟨w,_⟩
      · rw [e]
      · rw [w.ends.2.2.1]
        exact Nat.le_add_right _ _
    · exact le_rfl

def additions (x : Input F) (u v : Answer) := (pairsAt x v).card - (pairsAt x u).card

def singleBill (x : Input F) (b : Answer) (L : ℕ) (v : Answer) :=
  4 + 2*(additions x b v:ℝ) + (12*(L:ℝ)*logFactor x.rows) / Real.sqrt x.rows

theorem Charged.one_bill (h : Charged s W f) (cap : f.capacity x.rows = 1)
    (v : Valid (x,b)) (p : 0 < x.rows) (L : ℕ) :
    billLoop W f x b L ≤ singleBill x b L (output f x b L)*W x := by
  obtain ⟨i,k,a,g⟩ := h.pays v p L
  rw [cap] at a g
  have bnd : i ≤ additions x b (output f x b L) := by
    have eq := (one_count a.tour).trans (before_exit v p f L x.rows)
    unfold additions output
    omega
  have len : (k:ℝ) ≤ 12*(L:ℝ)*logFactor x.rows := by exact_mod_cast a.tour.total.1
  apply g.trans (mul_le_mul_of_nonneg_right _ (zero_le_one.trans (h.one p)))
  unfold singleBill
  have eq : 2 + 2*((1:ℕ):ℝ) = 4 := by norm_num
  rw [eq]
  gcongr

end Route
end NR53.Ordinary
