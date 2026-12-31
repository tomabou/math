import NR53.PageSparseClock
import NR53.HeavyGroupPaid
import NR53.HeavyPlan

/-! On each segment the mask of a record consists exactly of the axes whose entry precedes its end. -/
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

section
open Heavy.Group

section

abbrev Ranking (F : Type) := Job F × Plan × Table

def sectionAt (v : Ranking F) (k : ℕ) : Block :=
  ((v.1.width,v.1.count),(cut v.2.2 k,cut v.2.2 (k+1)),enter v.2.1 (v.2.2.2 k).1)

def stepRanks (v : Ranking F) (k : ℕ) (s : Heavy.State) : Heavy.State :=
  let u := (sectionAt v k).move (values s)
  (u.1,u.2, store s.2.2 (cut v.2.2 k) (Heavy.bids v.1.width s))

def ranking (v : Ranking F) :=
  scan (Heavy.initial v.1.width) (stepRanks v)

def compactBids (v : Ranking F) := (ranking v v.2.2.1).2.2

structure ProperRanks (v : Ranking F) : Prop where
  exact : Exact v.2.1 v.2.2
  last : start v.2.1 (pages v.2.1) = v.1.count
  blocks : ∀ k < v.2.2.1, Chain (sectionAt v k) v.1.rankInput.2

theorem proper_ranks {s₀ : Fin x.width → ℤ} (u : Outline x (Equiv.refl _) s₀ w) (r : Exact w d) :
    ProperRanks (x,w,d) := by
  refine ⟨r,u.last,?_⟩
  intro k h
  have e := r.walk k h
  have b := (cut_upper r (show k+1 ≤ d.1 from h)).trans_eq (r.last.trans u.last)
  refine ⟨show cut d k ≤ cut d (k+1) by have := e.add; omega,b,?_⟩
  intro t q f i g
  change cut d k ≤ t at q
  change t < cut d (k+1) at f
  have l := u.member _ e.page t (e.lower.trans q) (f.trans_le e.upper) ⟨i,g⟩
  change tab (fun _ => false) x.count (fun j => (x.flags j).2.2.2.2) t i = true ↔ _
  rw [tab_in _ _ (f.trans_le b)]
  exact l

variable {z₀ : Ranking F}

theorem ahead (p : ProperRanks z₀) (a : j < k) (b : k ≤ z₀.2.2.1) :
    cut z₀.2.2 j < cut z₀.2.2 k := by
  induction k,a using Nat.le_induction with
  | base =>
    rw [(p.exact.walk _ b).add]
    omega
  | succ k l ih =>
    rw [(p.exact.walk _ b).add]
    exact lt_of_lt_of_le (ih (by omega)) (Nat.le_add_right _ _)

end

/-! Exact reproduction of every priority read by the compressed update, including tie ranks. -/
section
variable {z₀ : Ranking F}
namespace ProperRanks
variable (pp : ProperRanks z₀)

include pp

theorem priorities (h : k ≤ z₀.2.2.1) :
    values (ranking z₀ k) =
      values (Heavy.prefixAt z₀.1.width z₀.1.rankInput.2 (cut z₀.2.2 k)) := by
  induction k with
  | zero => rw [pp.exact.zero]; rfl
  | succ k ih =>
    have v : k < z₀.2.2.1 := h
    change (sectionAt z₀ k).move (values (ranking z₀ k)) = _
    rw [ih (by omega)]
    exact (pp.blocks k v).exact (ahead pp (Nat.lt_succ_self _) h)

theorem later (h : j < k) (g : k ≤ z₀.2.2.1) :
    (ranking z₀ k).2.2 (cut z₀.2.2 j) =
      Heavy.bids z₀.1.width (ranking z₀ j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change store (ranking z₀ k).2.2 (cut z₀.2.2 k)
      (Heavy.bids z₀.1.width (ranking z₀ k)) (cut z₀.2.2 j) = _
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|b
    · rw [store_same]
    rw [store_other _ _ (ahead pp b (by omega)).ne]
    exact ih b (by omega)

theorem bid (h : k < z₀.2.2.1) :
    compactBids z₀ (cut z₀.2.2 k) = z₀.1.bids (cut z₀.2.2 k) := by
  have c : cut z₀.2.2 k < z₀.1.count :=
    (ahead pp h le_rfl).trans_eq (pp.exact.last.trans pp.last)
  rw [compactBids,pp.later h le_rfl]
  change _ = (Heavy.prefixAt z₀.1.width z₀.1.rankInput.2 z₀.1.count).2.2 _
  rw [Heavy.stored c]
  have j := pp.priorities h.le
  exact congrArg (fun v : Values => Heavy.bids z₀.1.width (v.1,v.2,fun _ _ => 0)) j

end ProperRanks
end

/-! One rank pass processes a whole run and publishes exactly one priority row at its initial position. -/
abbrev Phase (F : Type) := (Ranking F × ℕ) × Heavy.State

def rankUnit (x : Job F) := (x.width:ℝ)+2*x.count+2

theorem unit_width (x : Job F) : (x.width:ℝ) ≤ rankUnit x := by
  unfold rankUnit; linarith [Nat.cast_nonneg (α:=ℝ) x.count]

theorem unit_budget (x : Job F) : 1 ≤ rankUnit x := by
  unfold rankUnit; linarith [Nat.cast_nonneg (α:=ℝ) x.count,Nat.cast_nonneg (α:=ℝ) x.width]

def toTask (y : Phase F) : Heavy.Group.Task :=
  (sectionAt y.1.1 y.1.2,values y.2)

theorem fixed_task (F : Type) [Field F] [DecidableEq F] :
    Fixed F (toTask (F:=F)) := by
  have v := Fixed.var (F:=F) (X:=Phase F)
  have z := v.fst.fst
  have j := z.fst.fst
  have k := v.fst.snd
  have d := z.snd.snd.snd
  have e := d.get k
  have s := (z.snd.fst.snd.snd.get e.fst).snd
  have l := e.snd.pair (d.get (k.inc (.num 1))).snd
  exact ((j.snd.fst.fst.pair j.fst).pair (l.pair s)).pair (v.snd.fst.pair v.snd.snd.fst)

theorem paid_rank_step (a : ι → Phase F)
    (c : ∀ i, (toTask (a i)).1.hi ≤ (toTask (a i)).1.count) :
    Paid F a (fun i => stepRanks (a i).1.1 (a i).1.2 (a i).2)
      (fun i => rankUnit (a i).1.1.1) := by
  have b : Budget (fun i => rankUnit (a i).1.1.1) := fun i => unit_budget _
  have g := ((fixed_task F).paid a b).seq (paid_block _ c)
  have v := Fixed.var (F:=F) (X:=Phase F)
  have w := Fixed.var (F:=F) (X:=Phase F × ℕ)
  have p := v.fst.fst.fst.fst.snd.fst.fst
  have j := ((Fixed.num 2).times (w.fst.snd.fst.get w.snd)).times
    w.fst.fst.fst.fst.fst.snd.fst.fst
  have y := p.payTab (.int 0) (Heavy.fixed_cast (j.inc (w.fst.snd.snd.fst.get w.snd))) a b
    (fun _ => unit_width _)
  have t := Fixed.var (F:=F) (X:=Phase F × Mem ℤ)
  have d := (t.fst.fst.fst.snd.snd.snd.get t.fst.fst.snd).snd
  have q := (Paid.input.pair y).thenFixed (t.fst.snd.snd.snd.put d t.snd) b
  exact g.fst.pair (g.snd.pair q)

end

/-! The priority computation takes time linear in the width plus record count per requested row. It allocates no intervening priority rows. -/
def rankBill (z : Ranking F) := ((z.2.2.1:ℝ)+1)*rankUnit z.1

theorem paid_ranks (q : ι → Ranking F) (p₀ : ∀ i, ProperRanks (q i)) :
    Paid F q (fun i => compactBids (q i)) (fun i => rankBill (q i)) := by
  let n := fun i => (q i).2.2.1
  let h := fun i => rankUnit (q i).1
  have v : Budget h := fun _ => unit_budget _
  have r (i) : h i ≤ rankBill (q i) :=
    le_mul_of_one_le_left (v.nonneg _) (le_add_of_nonneg_left (by positivity))
  have b := v.grow r
  have u := Fixed.var (F:=F) (X:=Ranking F)
  have d (i) := (unit_width _).trans (r i)
  have l := ((Fixed.num 2).empty.paid q b).pair
    ((u.fst.fst.snd.fst.fst.payTab (.num 0) Fixed.right q b d).pair ((Fixed.int 0).empty.empty.paid q b))
  suffices Paid F q (fun i => ranking (q i) (n i)) (fun i => rankBill (q i)) from this.snd.snd
  refine Paid.loop (s:=fun i => ranking (q i)) (n:=n) b v 1 ?_
    (u.snd.snd.fst.paid q b) l (paid_rank_step _ ?_)
  · intro i
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (v.nonneg _)
  intro j
  exact ((p₀ j.1).blocks _ j.2.isLt).bound

/-! A directory may omit all bids except the rows read by the split calculation. Only differences of prefix sums inside a block are used. -/
section

def ranks (lit : Mem Bool) (x : Job F) : Ranking F :=
  (x,build lit x,table (build lit x))

theorem ranking_valid (v : ValidInput lit x U) : ProperRanks (ranks lit x) :=
  proper_ranks v.source.toOutline v.result.1.partition

def usingBook (lit : Mem Bool) (x : Job F) (S : Book F) (B : Grid ℤ) : DataSet F (Directory F) :=
  ((build lit x,stops lit x,x.flags,S,B),x.price,x.rows)

def RightSums (lit : Mem Bool) (x : Job F) (S : Book F) :=
  let d := table (build lit x)
  ∀ k < d.1, ∀ i < x.width, i ≠ (x.flags ((stops lit x).2 (d.2 k).1)).1 →
    (S (cut d (k+1)) i).2 - (S (cut d k) i).2 =
      (sums x (cut d (k+1)) i).2 - (sums x (cut d k) i).2

variable {S₀ : Book F}

def minimal (lit : Mem Bool) (x : Job F) (S : Book F) :=
  usingBook lit x S (compactBids (ranks lit x))

theorem same_job (v : ValidInput lit x U) (y : RightSums lit x S₀) :
    (access F).job (assemble (minimal lit x S₀)) = (access F).job (assemble (prepare lit x)) := by
  let f := access F
  let a := assemble (minimal lit x S₀)
  let b := assemble (prepare lit x)
  let d := table (build lit x)
  have u : ∀ k < d.1, f.flag a k = f.flag b k := by
    intro k h
    have e : f.bid a.1.1.2 (cut a.2 k) = f.bid b.1.1.2 (cut b.2 k) :=
      (ranking_valid v).bid h
    rw [Access.flag,Access.flag,e]
    rfl
  have z : rectangle d.1 x.width (f.field a) = rectangle d.1 x.width (f.field b) := by
    funext k i
    by_cases h : k < d.1
    · by_cases t : i < x.width
      · rw [rectangle_in _ h t,rectangle_in _ h t,Access.field,Access.field]
        by_cases w : i = f.pin (key a k)
        · rw [ite_eq_left w,ite_eq_left (show i = f.pin (key b k) from w)]
        rw [ite_eq_right w,ite_eq_right (show i ≠ f.pin (key b k) from w)]
        exact y k h i t w
      simp only [rectangle,tab_in _ _ h,tab_out _ _ (le_of_not_gt t)]
    simp only [rectangle,tab_out _ _ (le_of_not_gt h)]
  let r : Replace.Directive := (0,fun _ => 0,0,0,fun _ => false)
  have e : tab r d.1 (f.flag a) = tab r d.1 (f.flag b) := by
    funext i
    by_cases h : i < d.1
    · rw [tab_in _ _ h,tab_in _ _ h,u _ h]
    rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  exact congrArg₂ (fun t l => (((d.1,(x.width,t),l),x.price,x.changed,x.rows) : Job F)) e z

theorem same_compute (v : ValidInput lit x U) (y : RightSums lit x S₀) :
    (access F).compute (minimal lit x S₀) = Pages.update lit x := by
  simp only [Pages.update,Access.compute,Access.arg,same_job v y];rfl

end

end Compressed
end Pages

end NR53.Postorder.Split
