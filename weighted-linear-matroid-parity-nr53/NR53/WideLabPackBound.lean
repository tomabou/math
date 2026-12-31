import NR53.WideLabPackParts
import NR53.PageSparseCompact

/-! Inside one part no split flag occurs, so every adjacent invariant propagates to its final column. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Pack
open Finset Matrix Skew Front Nested Postorder.Split Postorder.Split.Pages
open Contacts.Remap.Runs
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d v : Table} {f f₀ f₁ : Mem Bool} {w : Ids}

theorem head (n : ℕ) (f : Mem Bool) : Postorder.Split.cut (parts n f) 0 = 0 := by
  rw [parts,cut_final (Nat.zero_le _)]
  simp [prior]

theorem step (h : k < (parts n f).1) : Postorder.Split.cut (parts n f) k < Postorder.Split.cut (parts n f) (k+1) := by
  let w := enumerate f n
  change k < w.1 at h
  rw [parts,cut_final h.le,cut_final h,prior_succ]
  cases k with
  | zero => simp [prior]
  | succ k => rw [prior_succ];exact Nat.succ_lt_succ (enum_lt f n (Nat.lt_succ_self _) h)

theorem stop_hit (h : k < (parts n f).1) :
    tip (parts n f) k < n ∧ f (tip (parts n f) k) = true := by
  rw [parts,tip_final (w:=enumerate f n) h]
  exact (enumerate_spec f n).valid _ h

theorem within (h : k < (parts n f).1) (a : Postorder.Split.cut (parts n f) k ≤ i)
    (b : i < tip (parts n f) k) : f i = false := by
  apply Bool.eq_false_iff.mpr
  intro r
  obtain ⟨j,z,q⟩ := (enumerate_spec f n).all _ (b.trans (stop_hit h).1) r
  let w := enumerate f n
  change k < w.1 at h
  change j < w.1 at z
  change w.2 j = i at q
  rw [parts,cut_final h.le] at a
  rw [parts,tip_final h] at b
  have e : j < k := by
    rcases lt_trichotomy j k with y|rfl|y
    · exact y
    · omega
    have : w.2 k < w.2 j := enum_lt f n y z
    omega
  rw [prior,ite_eq_right (by omega)] at a
  rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt e) with m|m
  · rw [m] at q;omega
  have : w.2 j < w.2 (k-1) := enum_lt f n m (by change _ < w.1;omega)
  omega

theorem along {X : Type*} {v : ℕ → X}
    (h : k < (parts n f).1) (a : Postorder.Split.cut (parts n f) k ≤ i) (b : i ≤ j)
    (c : j ≤ tip (parts n f) k)
    (e : ∀ i, i+1 < n → f i = false → v i = v (i+1)) :
    v i = v j := by
  induction j,b using Nat.le_induction with
  | base => rfl
  | succ j b ih =>
    exact (ih (by omega)).trans (e j (lt_of_le_of_lt c (stop_hit h).1)
      (within h (a.trans b) c))

theorem blocks (s : Stops n f) (e : ∀ i, i+1 < n → f i = false → p i = p (i+1)) :
    Blocks n p (parts n f) := by
  refine ⟨head n f,last s,fun _ b => step b,?_⟩
  intro k h i a b
  exact along h a (Nat.le_sub_one_of_lt b) le_rfl e

/-! A strip contains the header of each old record, the compulsory boundaries and a short vector of addresses to monitor. -/
section
open Branched.Reduce

abbrev Strip := (ℕ × Mem Replace.Directive) × Mem Bool × Ids
namespace Strip
variable (x : Strip)
abbrev count := x.1.1
abbrev flags := x.1.2
abbrev endBit := x.2.1
abbrev watch := x.2.2
def key (i : ℕ) := (x.flags i).1
def mask (k : ℕ) := (x.flags k).2.2.2.2
def entry (k i : ℕ) := x.mask k (x.watch.2 i)
def finish (k : ℕ) :=
  x.endBit k || !(masks (x.entry k) (x.entry (k+1)) x.watch.1)
def boundary := tab false x.count x.finish
def table := parts x.count x.boundary

theorem inside (a : k < x.count) :
    x.boundary k = false ↔ x.endBit k = false ∧
      ∀ i : Fin x.watch.1, x.entry k i.val = x.entry (k+1) i.val := by
  simp only [boundary,tab_in _ _ a,finish,Bool.or_eq_false_iff,Bool.not_eq_false',masks_ok]

end Strip
variable {x : Strip}

structure Strata (x : Strip) (n r : ℕ) : Prop where
  last : Stops x.count x.endBit
  eqKey : ∀ k, k+1 < x.count → x.endBit k = false → x.key k = x.key (k+1)
  grow : ∀ k, k+1 < x.count → x.endBit k = false →
    ∀ i < n, x.mask k i = true → x.mask (k+1) i = true
  row : ∀ k, k+1 < x.count → x.endBit k = false →
    ∀ i < r, x.mask (k+1) i = true → x.mask k i = true
  active : ∀ k, k+1 < x.count → x.endBit k = false → ∃ i < r, x.mask k i = true
  nest : ∀ k l, k ≤ l → l < x.count → ∀ i < n, x.mask k i = true →
    x.mask l i = true → ∀ j < n, x.mask k j = true → x.mask l j = true
  rows : r ≤ n
  valid : ∀ i, i < x.watch.1 → x.watch.2 i < n

end

end

/-! A monitored coordinate can enter during a row-preserving interval at most once over the whole tape. -/
section
variable {F : Type} [Field F] [DecidableEq F]
  {i j k l n m o t r b a q : ℕ} {ι : Type*} {T : ι → ℝ}
  {p : Mem ℕ} {d : Table} {f f₀ f₁ : Mem Bool} {w : Ids}
open Branched.Reduce
variable {x : Strip}

namespace Strata
variable (v : Strata x n r)

include v

theorem separated (i : ℕ) (t : i < n)
    (a : k+1 < x.count) (b : l+1 < x.count)
    (d : x.endBit k = false) (e : x.endBit l = false)
    (u : x.mask k i = false ∧ x.mask (k+1) i = true)
    (w : x.mask l i = false ∧ x.mask (l+1) i = true) :
    k ≤ l := by
  by_contra! h
  obtain ⟨j,m,y⟩ := v.active l b e
  have m₀ := m.trans_le v.rows
  have z := v.grow _ b e j m₀ y
  have f := v.nest (l+1) (k+1) (by omega) a i t w.2 u.2 j m₀ z
  have g := v.row k a d j m f
  have s := v.nest _ _ h (by omega) j m₀ z g i t w.2
  exact Bool.false_ne_true (u.1.symm.trans s)

theorem new_mark (a : k < x.count) (d : x.endBit k = false)
    (w : x.boundary k = true) :
    k+1 < x.count ∧ ∃ i < x.watch.1, x.entry k i = false ∧ x.entry (k+1) i = true := by
  have b : k+1 < x.count := by
    by_contra! h
    exact Bool.false_ne_true (d.symm.trans (v.last k (by omega)))
  refine ⟨b,?_⟩
  by_contra! g
  rw [(x.inside a).mpr ⟨d,?_⟩] at w
  · exact Bool.false_ne_true w
  intro i
  apply Bool.eq_iff_iff.mpr
  exact ⟨v.grow k b d _ (v.valid _ i.isLt),fun m =>
    by_contradiction (fun y => g _ i.isLt (Bool.eq_false_iff.mpr y) m)⟩

theorem card : x.table.1 ≤ (marks x.count x.endBit).card + x.watch.1 := by
  rw [Strip.table,parts_count]
  let A := marks x.count x.boundary \ marks x.count x.endBit
  have hit (k) (y : k ∈ A) := by
    obtain ⟨b,d⟩ := mem_sdiff.mp y
    obtain ⟨b,e⟩ := mem_filter.mp b
    exact show x.endBit k = false ∧ k+1 < x.count ∧
      ∃ i < x.watch.1, x.entry k i = false ∧ x.entry (k+1) i = true from
      have f : x.endBit k = false := Bool.eq_false_iff.mpr (fun r => d (mem_filter.mpr ⟨b,r⟩))
      ⟨f,v.new_mark (mem_range.mp b) f e⟩
  have u (a : ↥A) := (hit a a.property).2.2
  choose i e z using u
  have s : Function.Injective (fun a => (⟨i a,e a⟩ : Fin x.watch.1)) := by
    intro a b r
    have h : i a = i b := congrArg Fin.val r
    have g := z a
    rw [h] at g
    obtain ⟨d,t,_⟩ := hit a a.property
    obtain ⟨f,k,_⟩ := hit b b.property
    exact Subtype.ext (le_antisymm
      (v.separated _ (v.valid _ (e b)) t k d f g (z b))
      (v.separated _ (v.valid _ (e b)) k t f d (z b) g))
  have c : A.card ≤ x.watch.1 := by simpa using Fintype.card_le_of_injective _ s
  have y : marks x.count x.boundary ⊆ marks x.count x.endBit ∪ A := by
    intro k m
    exact mem_union.mpr (or_iff_not_imp_left.mpr (fun t => mem_sdiff.mpr ⟨m,t⟩))
  exact (card_le_card y).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

end Strata

/-! Each interval has one old pivot and constant monitored mask. Its remaining coordinates can enter but cannot leave. -/
section
local notation "pt" => Postorder.Split.cut

structure Pieces (x : Strip) (n r : ℕ) (d : Table) : Prop where
  blocks : Blocks x.count x.key d
  next : ∀ k, k < d.1 → ∀ o, pt d k ≤ o → o < tip d k → x.endBit o = false
  fixed : ∀ k, k < d.1 → ∀ o, pt d k ≤ o → o ≤ tip d k →
    ∀ i, i < x.watch.1 → x.entry o i = x.entry (tip d k) i
  grow : ∀ k, k < d.1 → ∀ o p, pt d k ≤ o → o ≤ p → p ≤ tip d k →
    ∀ i < n, x.mask o i = true → x.mask p i = true
  row : ∀ k, k < d.1 → ∀ o, pt d k ≤ o → o ≤ tip d k →
    ∀ i < r, x.mask (tip d k) i = true → x.mask o i = true

theorem Strata.ranges (v : Strata x n r) : Pieces x n r x.table := by
  have w : Stops x.count x.boundary := by
    intro k a
    rw [Strip.boundary,tab_in _ _ (show k < x.count by omega),Strip.finish,v.last k a,
      Bool.true_or]
  have b : Blocks x.count x.key x.table :=
    blocks w (fun k h u => v.eqKey k h (((x.inside (by omega)).mp u).1))
  have s (k) (h : k < x.table.1) (i) (a : pt x.table k ≤ i) (u : i < tip x.table k) :
      x.endBit i = false :=
    ((x.inside (u.trans (b.room h))).mp (within h a u)).1
  refine ⟨b,s,?_,?_,?_⟩
  · intro k h o a m i l
    exact along (v:=fun t => x.entry t i) h a m le_rfl
      (fun _ q e => ((x.inside (by omega)).mp e).2 ⟨_,l⟩)
  · intro k h o p a z y i l f
    induction p,z using Nat.le_induction with
    | base => exact f
    | succ p z ih =>
      exact v.grow _ (y.trans_lt (b.room h)) (s k h _ (a.trans z) y) _ l
        (ih (by omega))
  intro k h o a z i l f
  have result (p) (m : o ≤ p) (y : p ≤ tip x.table k) :
      x.mask p i = true → x.mask o i = true := by
    induction p,m using Nat.le_induction with
    | base => exact id
    | succ p m ih =>
      exact fun z => ih (by omega)
        (v.row _ (y.trans_lt (b.room h)) (s k h _ (a.trans m) y) _ l z)
  exact result _ z le_rfl f

/-! Every monitored bit is inspected separately. The enclosing tabulation charges one linear scan per old column and an array of interval boundaries. -/
def fee (x : Strip) : ℝ := (x.count+1:ℝ) * (x.watch.1+1:ℝ)
theorem unit_fee (x : Strip) : (x.count+1:ℝ) ≤ fee x :=
  le_mul_of_one_le_right (by positivity) (by simp)

theorem paid_finish (a : ι → Strip × ℕ) :
    Paid F a (fun i => (a i).1.finish (a i).2) (fun i => ((a i).1.watch.1+1:ℝ)) := by
  let r := Fixed.var (F:=F) (X:=((Strip × ℕ) × ℕ) × Bool)
  let w := Fixed.var (F:=F) (X:=Strip × ℕ)
  let z := r.fst.fst
  have i := z.fst.snd.snd.snd.get r.fst.snd
  have t := z.fst.fst.snd
  have f := (t.get z.snd).snd.snd.snd.snd.get i
  have g := (t.get (z.snd.inc (.num 1))).snd.snd.snd.snd.get i
  have p := f.branch (g.branch r.snd (Fixed.bit false)) (g.branch (Fixed.bit false) r.snd)
  have b : Budget (fun i => ((a i).1.watch.1+1:ℝ)) := fun i => by simp
  have q := w.fst.snd.snd.fst.payScan (Fixed.bit true) p a b
    (fun _ => le_add_of_nonneg_right zero_le_one)
  exact (((w.fst.snd.fst.get w.snd).paid a b).pair q).thenFixed
    (Fixed.left.either Fixed.right.neg) b

theorem paid_boundary (a : ι → Strip) :
    Paid F a (fun i => (a i).boundary) (fun i => fee (a i)) := by
  let n := fun i => (a i).count
  let h := fun i => ((a i).watch.1+1:ℝ)
  have b : Budget (fun i => fee (a i)) := fun i =>
    (show (1:ℝ) ≤ (a i).count+1 by simp).trans (unit_fee _)
  have u (i) : (n i:ℝ)*h i ≤ ((1:ℕ):ℝ)*fee (a i) := by
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (show 0 ≤ h i by unfold h;positivity)
  exact Paid.tabulate (n:=n) (f:=fun i => (a i).finish) (base:=fun _ => false)
    b (show Budget h from fun _ => by unfold h;simp) 1 u Paid.input.fst.fst
    ((Fixed.bit false).paid a b) (paid_finish (fun j : Tick n => (a j.1,j.2.val)))

theorem paid_final (a : ι → Ids) (b : Budget T) (h : ∀ i, ((a i).1+1:ℝ) ≤ T i) :
    Paid F a (fun i => final (a i)) T := by
  let y := Fixed.var (F:=F) (X:=Ids × ℕ)
  have p := Fixed.by_test (y.snd.eq (.num 0)) (.num 0)
    ((y.fst.snd.get (y.snd.dec (.num 1))).inc (.num 1))
  exact Paid.input.fst.pair ((Fixed.left.inc (.num 1)).payTab
    ((Fixed.num 0).pair (.num 0)) (y.snd.pair p) a b (fun i => by push_cast;exact h i))

theorem paid_table (a : ι → Strip) :
    Paid F a (fun i => (a i).table) (fun i => fee (a i)) := by
  have b : Budget (fun i => fee (a i)) := fun i =>
    (show (1:ℝ) ≤ (a i).count+1 by simp).trans (unit_fee _)
  let y := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  have w := (Paid.input.fst.fst.pair (paid_boundary (F:=F) a)).seq
    (Fixed.left.enumerate (y.fst.snd.get y.snd) _ b (fun i =>
      (le_add_of_nonneg_right zero_le_one).trans (unit_fee _)))
  refine w.seq (paid_final _ b ?_)
  intro i
  refine le_trans ?_ (unit_fee (a i))
  exact add_le_add_left (Nat.cast_le.mpr (show (parts _ _).1 ≤ (a i).count by
    rw [parts_count]
    exact (card_filter_le ..).trans_eq (card_range _))) _

end

end

end NR53.Wedge.Spin.Deferred.Ledger.Pack
