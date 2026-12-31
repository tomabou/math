import NR53.PageSparseSeek

/-! Every subinterval in a valid postorder job has a strictly increasing cumulative duration. -/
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

theorem cut_upper (r : Exact w d) (a : k ≤ d.1) : cut d k ≤ cut d d.1 := by
  have q (u : ℕ) (s : k ≤ u) (g : u ≤ d.1) : cut d k ≤ cut d u := by
    induction u,s using Nat.le_induction with
    | base => exact le_rfl
    | succ u l h =>
      rw [(r.walk _ g).add]
      exact le_trans (h (by omega)) (Nat.le_add_right _ _)
  exact q d.1 a le_rfl

theorem valid_index (r : Exact w d) (h : start w (pages w) = n) (q : k < d.1)
    (t : j ≤ len d k) : cut d k+j < n := by
  have b := cut_upper r (show k+1 ≤ d.1 from q)
  rw [(r.walk _ q).add,r.last,h] at b
  omega

theorem price_clock (u : Prepared x e r α π p s P₀ A₀ A Z W)
    (h : ∀ j ≤ len d k, cut d k+j < x.count) :
    Streak.Clock ((x.session e).timeAt (cut d k)) (len d k) := by
  refine ⟨by simp [Session.timeAt,Session.elapsed],fun t v => ?_⟩
  obtain ⟨_,_,a⟩ := u.point (h t v)
  have b := a.pos
  simp only [Session.timeAt,Session.elapsed,sum_range_succ]
  omega

def Covered (y : Draft F) :=
  ∀ o < y.1.count, ∀ i, i ≠ pin y o → readCell y o i ≠ 0 →
    y.2.2.2 o < y.2.1.1 ∧ whereAt y (y.2.2.2 o) i = o

theorem slot_at (u : Prepared x e r α π p s P₀ A₀ A Z W)
    (v : Source f x e s z) (l : Slice z.1.1 d k)
    (a : j ≤ len d k) (g : cut d k+j < x.count) :
    let o := cut d k+j
    twice ((x.flags o).2.2.1 - (x.flags (cut d k)).2.2.1) =
      (x.session e).timeAt (cut d k) j ∧
    twice ((x.flags o).2.2.1 - (x.flags (cut d k)).2.2.1 + (x.flags o).2.2.2.1) =
      (x.session e).timeAt (cut d k) (j+1) := by
  dsimp only
  rw [fee_diff v u l a,Session.timeAt, Session.timeAt,fee_next u g,two_mul,two_mul]
  exact ⟨rfl,rfl⟩

/-! Every non-pivot coefficient in the dense mathematical output is written by the search in its own split interval. -/
set_option maxHeartbeats 850000 in
theorem exact_cover (v : ValidInput lit x U) :
    Covered (draft x (update lit x)) := by
  intro o h i d g
  change o < x.count at h
  let b := update lit x
  let y := draft x b
  let k := assign b.1 x.count o
  have r := v.result.1
  obtain ⟨c,j,m,l⟩ := owner r.partition v.source.last h
  change k < b.1.1 at c
  change j ≤ len b.1 k at m
  change o = cut b.1 k + j at l
  obtain ⟨_,_,_,_,_,_,_,_,u,_⟩ := v.licensed
  have p := r.partition.walk k c
  have z (a) (w : a ≤ len b.1 k) : cut b.1 k + a < x.count :=
    valid_index r.partition v.source.last c w
  have clock := price_clock u z
  have e (a) (w : a ≤ len b.1 k) := slot_at u v.source p w (z a w)
  have f := e j m
  dsimp only at f
  rw [← l] at f
  let t := (b.2.2.1.2 i k).1
  have q : Streak.Slot ((x.session (Equiv.refl (Fin x.width))).timeAt (cut b.1 k)) t j := by
    unfold Streak.Slot
    dsimp only [b]
    rw [← f.1,← f.2]
    change i ≠ (b.2.2.1.1 k).1 at d
    change Delayed.query b.2.2.1 k i
      (twice ((x.flags o).2.2.1 - (x.flags (cut b.1 k)).2.2.1))
      (twice ((x.flags o).2.2.1 - (x.flags (cut b.1 k)).2.2.1 + (x.flags o).2.2.2.1)) ≠ 0 at g
    unfold Delayed.query at g
    rw [ite_eq_right d] at g
    exact of_not_not fun h => g (ite_eq_right h)
  refine ⟨c,?_⟩
  change cut b.1 k + Bisect.boundary (test y k i) x.count = o
  refine (congrArg (cut b.1 k + ·) (detect (p:=test y k i) (by omega : j ≤ x.count) m clock q ?_ ?_)).trans l.symm
  · intro a w
    dsimp only [test,y,draft,t,b]
    rw [ite_eq_left (decide_eq_true w),← (e a w.le).2]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_le]
  intro a w
  exact ite_eq_right (show ¬ decide (a < len y.2.1 k) = true from fun h => (not_lt_of_ge w) (of_decide_eq_true h))

end Compressed
end Pages

end NR53.Postorder.Split
