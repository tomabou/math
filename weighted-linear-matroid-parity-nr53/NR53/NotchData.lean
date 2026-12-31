import NR53.NotchTable
import NR53.LeadFull
import NR53.FixedLogic

/-! Static pages of old records. Membership within a page is described by one entry index per axis. Singleton pages may have no row. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}

section
variable {w : Plan} {a b : Cursor} {i u : ℕ}

section
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c h : Fin n}

section

structure Outline (x : Job F) (e : Fin n ≃ Fin x.width) (s : Fin n → ℤ) (w : Plan) : Prop where
  size : width w = x.width
  flips : active w = x.changed
  proper : Proper w
  last : start w (pages w) = x.count
  member : ∀ j < pages w, ∀ k, start w j ≤ k → k < stop w j → ∀ i,
    (x.archive e).zone k i ↔ enter w j (e i).val ≤ k
  rows : ∀ j < pages w, ∀ i, s i = 1 →
    enter w j (e i).val < stop w j → enter w j (e i).val ≤ start w j
  meets : ∀ j < pages w, start w j + 1 < stop w j →
    ∃ i, s i = 1 ∧ (x.archive e).zone (start w j) i
  wide : ∀ j < pages w, ∀ k, start w j ≤ k → k+1 < stop w j →
    ∃ c, (x.archive e).zone k c ∧ IndexStack.wide c {i | (x.archive e).zone k i}
  pin : ∀ j < pages w, ∀ k, start w j ≤ k → k < stop w j →
    (x.flags k).1 = (x.flags (start w j)).1

theorem starts (u : Proper w) (a : j ≤ k) (b : k ≤ pages w) : start w j ≤ start w k := by
  induction k,a using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [succ]
    exact (ih (by omega)).trans (u _ b).le

namespace Outline
variable (v : Outline x e s w)
include v

theorem limit (b : j < pages w) : stop w j ≤ x.count := by
  rw [← v.last,← succ]
  exact starts v.proper b le_rfl

theorem from_row (b : j < pages w) (u : start w j ≤ k) (h : k < stop w j)
    (y : (x.archive e).zone k c) (m : s c = 1) : (x.archive e).zone (start w j) c :=
  (v.member j b _ le_rfl (v.proper _ b) c).mpr
    (v.rows _ b c m (((v.member _ b _ u h _).mp y).trans_lt h))

end Outline

end

/-! Every slice of the splitter satisfies the old-side and broadness conditions. The old pin is shared by all its members. -/
namespace Outline
variable (v : Outline x e s w)

section

include v

theorem marked (g : Exact w d) :
    MarkedRuns (x.archive e) s d.1 (cut d) (len d) := by
  constructor
  · intro k b t a
    have u := g.walk _ b
    have r := u.upper
    rw [u.add] at r
    exact v.wide _ u.page _ (u.lower.trans (Nat.le_add_right _ _)) (by omega)
  intro k b t a i m f
  have u := g.walk _ b
  have r := u.upper
  rw [u.add] at r
  have c := v.from_row u.page (u.lower.trans (Nat.le_add_right _ _)) (by omega) m f
  exact (v.member _ u.page _ (u.lower.trans (Nat.le_add_right _ _)) (by omega) i).mpr
    (((v.member _ u.page _ le_rfl (v.proper _ u.page) _).mp c).trans
      (u.lower.trans (Nat.le_add_right _ _)))

theorem constant (y : Slice w d k) (m : x.changed (e c).val = true)
    (h : t ≤ len d k) :
    (x.archive e).zone (cut d k+t) c ↔ (x.archive e).zone (cut d k) c := by
  have r := y.upper
  rw [y.add] at r
  rw [v.member _ y.page _ (y.lower.trans (Nat.le_add_right _ _)) (by omega),
    v.member _ y.page _ y.lower (by omega)]
  exact y.stable _ ((e c).isLt.trans_eq v.size.symm) (by rw [v.flips];exact m) _ h

theorem shared (d₀ : Prepared x e r α π p s P₀ A₀ A Z W) (y : Slice w d k) :
    ∃ j, SameKey (x.archive e) (cut d k) (len d k) j := by
  have u := y.upper
  rw [y.add] at u
  have a := v.limit y.page
  have l (i) (z : i ≤ len d k) : cut d k + i < x.count := by omega
  obtain ⟨j,_,h⟩ := d₀.point (show cut d k < x.count by omega)
  have b (i) (z : i ≤ len d k) : (x.flags (cut d k+i)).1 = (e j).val :=
    (v.pin _ y.page _ (y.lower.trans (Nat.le_add_right _ _)) (by omega)).trans
      ((v.pin _ y.page _ y.lower (by omega)).symm.trans h.pivot)
  refine ⟨j,l,b,?_⟩
  intro i z
  obtain ⟨j',_,q⟩ := d₀.point (l i z)
  have f : j' = j := e.injective (Fin.ext (q.pivot.symm.trans (b _ z)))
  exact f ▸ q.unit

end

/-! If a coordinate first appears strictly inside two pages, a row of the first must be present throughout the second. Laminarity forces the coordinate to have been present already. -/
section

include v

theorem no_second (d : x.shape.Sound) (i : Fin n) (u : j < k)
    (a : Internal w j (e i).val) (b : Internal w k (e i).val) : False := by
  let t := enter w j (e i).val
  let t' := enter w k (e i).val
  have l := starts v.proper u b.1.le
  rw [succ] at l
  have m : t ≤ start w k := a.2.2.le.trans l
  have r : t' < x.count := b.2.2.trans_le (v.limit b.1)
  have e₀ : start w k < x.count := b.2.1.trans r
  have e₁ := m.trans_lt e₀
  have p := (v.member j a.1 t a.2.1.le a.2.2 i).mpr le_rfl
  have q := (v.member k b.1 t' b.2.1.le b.2.2 i).mpr le_rfl
  have z := d.up (m.trans b.2.1.le) r ((in_mask e₁ e i).mpr p) ((in_mask r e i).mpr q)
  obtain ⟨c,g,y⟩ := v.meets j a.1 ((Nat.succ_le_of_lt a.2.1).trans_lt a.2.2)
  have g₀ := (v.member j a.1 _ le_rfl (v.proper _ a.1) c).mp y
  have g₁ := (v.member j a.1 t a.2.1.le a.2.2 c).mpr (g₀.trans a.2.1.le)
  have g₂ := (in_mask r e c).mp (z ((in_mask e₁ e c).mpr g₁))
  have g₃ := v.from_row b.1 b.2.1.le b.2.2 g₂ g
  have z' := d.up m e₀ ((in_mask e₁ e c).mpr g₁) ((in_mask e₀ e c).mpr g₃)
  exact b.2.1.not_ge ((v.member k b.1 _ le_rfl (v.proper _ b.1) i).mp
    ((in_mask e₀ e i).mp (z' ((in_mask e₁ e i).mpr p))))

theorem unique (d : x.shape.Sound) : Once w := by
  intro i u j k a b
  have r := (mem_range.mp (mem_filter.mp u).1).trans_eq v.size
  obtain ⟨i,h⟩ := e.surjective ⟨i,r⟩
  rcases lt_trichotomy j k with t|t|t
  · exact (v.no_second d i t (by rw [h];exact a) (by rw [h];exact b)).elim
  · exact t
  exact (v.no_second d i t (by rw [h];exact b) (by rw [h];exact a)).elim

end

end Outline

end

/-! Only one scalar minimum scan per subrun, followed by one table write. -/
section
variable {ι : Type*} {T : ι → ℝ}

abbrev Query := (Plan × ℕ) × Table

theorem paid_next (a : ι → Plan × Cursor) (h : Budget T)
    (r : ∀ i, (width (a i).1 : ℝ) ≤ T i) :
    Paid F a (fun i => next (a i).1 (a i).2) T := by
  have w := Fixed.var (F:=F) (X:=Plan × Cursor)
  have p := Fixed.var (F:=F) (X:=((Plan × Cursor) × ℕ) × ℕ)
  have v := (p.fst.fst.fst.snd.snd.get p.fst.fst.snd.fst).snd.get p.fst.snd
  have t := (p.fst.fst.fst.snd.fst.get p.fst.snd).both (p.fst.fst.snd.snd.lt v)
  have b : Paid F a (fun i => boundary (a i).1 (a i).2) T :=
    w.fst.fst.snd.payScan (w.fst.snd.snd.get w.snd.fst).fst
      ((t.both (v.lt p.snd)).branch v p.snd) a h r
  have e := Fixed.var (F:=F) (X:=(Plan × Cursor) × ℕ)
  have d := e.fst.snd.fst
  have f := (e.fst.fst.snd.snd.get d).fst
  exact (Paid.input.pair b).thenFixed
    (Fixed.by_test (d.lt e.fst.fst.fst.fst)
      ((Fixed.by_test (e.snd.eq f) (d.inc (.num 1)) d).pair e.snd) e.fst.snd) h

theorem paid_note (a : ι → Query) (h : Budget T)
    (r : ∀ i, (width (a i).1.1 : ℝ) ≤ T i) :
    Paid F a (fun i => note (a i).1.1 (a i).1.2 (a i).2) T := by
  have w := Fixed.var (F:=F) (X:=Query)
  have b := w.snd.snd.get w.fst.snd
  have c := w.fst.snd.inc (.num 1)
  have p := Fixed.by_test (b.fst.lt w.fst.fst.fst.fst) c w.snd.fst
  have u := (w.fst.fst.pair b).paid a h
  have v := u.seq (paid_next _ h r)
  have d := Fixed.var (F:=F) (X:=(Mem Cursor × ℕ) × Cursor)
  exact (p.paid a h).pair ((((w.snd.snd.pair c).paid a h).pair v).thenFixed
    (d.fst.fst.put d.fst.snd d.snd) h)

/-! Bound the entire splitter by the width times the number of coarse pages and marked coordinates, with no factor for the height. -/
def work (w : Plan) := ((fuel w:ℝ)+1) * ((width w:ℝ)+1)

theorem work_le (w : Plan) : (width w:ℝ)+1 ≤ work w := by
  unfold work
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem paid_table (F : Type) [Field F] [DecidableEq F] (a : ι → Plan) :
    Paid F a (fun i => table (a i)) (fun i => work (a i)) := by
  let U := fun i => (width (a i):ℝ)+1
  have hu : Budget U := fun _ => by simp [U]
  have h : Budget (fun i => work (a i)) := hu.grow (fun i => work_le _)
  let n := fun i => fuel (a i)
  have w := Fixed.var (F:=F) (X:=Plan)
  have v := Fixed.var (F:=F) (X:=Plan × ℕ)
  have e := w.fst.snd.enumerate (v.fst.snd.fst.get v.snd) a h (fun i =>
    (le_add_of_nonneg_right zero_le_one).trans (work_le _))
  have p := Fixed.var (F:=F) (X:=ℕ × Ids)
  have u : Paid F a n (fun i => work (a i)) :=
    ((w.fst.fst.paid a h).pair e).thenFixed (p.fst.inc p.snd.fst) h
  apply Paid.loop (s:=fun i => log (a i)) h hu 1 _ u
  · exact ((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)).empty).paid a h
  · exact paid_note (fun j : Tick n => ((a j.1,j.2.val),log (a j.1) j.2.val))
      (hu.pull Sigma.fst) (fun _ => le_add_of_nonneg_right zero_le_one)
  intro i
  dsimp only [U,n,work]
  push_cast
  rw [one_mul]
  gcongr
  simp

end

/-! A run input uses scalar accessors for the pivot, formation time and accumulated shears. Each accessor must be implemented with fixed cost by a term of the machine language. -/
section
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c h : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}

abbrev DataSet (F H : Type) := (Plan × H) × Mem ℤ × Grid F
abbrev Datum (F H : Type) := DataSet F H × Table

structure Access (F H : Type) where
  bid : H → Grid ℤ
  pin : H × ℕ → ℕ
  time : (H × ℕ) × ℕ → ℤ
  sum : ((H × ℕ) × ℕ) × ℕ → F

structure Elementary (f : Access F H) : Prop where
  bid : Fixed F f.bid
  pin : Fixed F f.pin
  time : Fixed F f.time
  sum : Fixed F f.sum

structure Source (f : Access F H) (x : Job F) (e : Fin n ≃ Fin x.width)
    (s : Fin n → ℤ) (z : DataSet F H) : Prop extends Outline x e s z.1.1 where
  base : z.2 = (x.price,x.rows)
  bid : f.bid z.1.2 = x.bids
  pad : ∀ k < x.count, ∀ i, x.width ≤ i → (x.flags k).2.2.2.2 i = false
  pivot : ∀ j < pages z.1.1, f.pin (z.1.2,j) = (x.flags (start z.1.1 j)).1
  fee : ∀ j < pages z.1.1, ∀ k, start z.1.1 j ≤ k → k < stop z.1.1 j →
    f.time ((z.1.2,j),k) = (x.flags k).2.2.1
  duration : ∀ j < pages z.1.1, ∀ k, start z.1.1 j ≤ k → k < stop z.1.1 j →
    f.time ((z.1.2,j),k+1) - f.time ((z.1.2,j),k) = (x.flags k).2.2.2.1
  add : ∀ j < pages z.1.1, ∀ k, start z.1.1 j ≤ k → k < stop z.1.1 j →
    ∀ i, (e i).val ≠ f.pin (z.1.2,j) →
    f.sum (((z.1.2,j),(e i).val),k+1) - f.sum (((z.1.2,j),(e i).val),k) =
      (x.archive e).col k i

def assemble (z : DataSet F H) : Datum F H := (z,table z.1.1)

abbrev key (g : Datum F H) (k : ℕ) := (g.1.1.2,(g.2.2 k).1)
abbrev plan (g : Datum F H) := g.1.1.1
abbrev first (g : Datum F H) (k i : ℕ) := enter (plan g) (g.2.2 k).1 i

namespace Access
variable (f : Access F H) (g : Datum F H)

def flag (k : ℕ) : Replace.Directive :=
  (f.pin (key g k),f.bid g.1.1.2 (cut g.2 k),f.time (key g k,cut g.2 k),
    f.time (key g k,cut g.2 (k+1)) - f.time (key g k,cut g.2 k),
    tab false (width (plan g)) (fun i => decide (first g k i < cut g.2 (k+1))))

def field (k i : ℕ) :=
  if i = f.pin (key g k) then (1:F) else
    f.sum ((key g k,i),cut g.2 (k+1)) - f.sum ((key g k,i),cut g.2 k)

def waitAt (k i : ℕ) :=
  f.time (key g k,max (cut g.2 k) (min (cut g.2 (k+1)) (first g k i))) -
    f.time (key g k,cut g.2 k)

def job : Job F :=
  ((g.2.1,(width (plan g),tab (0,fun _ => 0,0,0,fun _ => false) g.2.1 (f.flag g)),
      rectangle g.2.1 (width (plan g)) (f.field g)),g.1.2.1,active (plan g),g.1.2.2)

def lag : Grid ℤ :=
  tab (fun _ => 0) g.2.1 (fun k => tab 0 (width (plan g)) (f.waitAt g k))

def arg : Pass F := (f.job g, f.lag g)

end Access

end

end

/-! Read the total duration and the delay of a subrun by differences of scalar formation times. The entry index is clamped to both endpoints. -/
section
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical

section
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c h : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
namespace Source
variable (v : Source f x e s z)
  (u : Prepared x e r α π p s P₀ A₀ A Z W) (q : Slice z.1.1 d k)

include v u q

theorem elapsed (a : t ≤ len d k + 1) :
    f.time (key (z,d) k,cut d k+t) - f.time (key (z,d) k,cut d k) =
      (x.session e).elapsed (cut d k) t := by
  induction t with
  | zero => simp [Session.elapsed]
  | succ t ih =>
    have m := q.upper
    rw [q.add] at m
    have b : cut d k+t < stop z.1.1 (d.2 k).1 := by omega
    obtain ⟨_,_,e₀⟩ := u.point (b.trans_le (v.limit q.page))
    have e₁ := v.duration _ q.page _ (q.lower.trans (Nat.le_add_right _ _)) b
    rw [← Nat.add_assoc,Session.elapsed,sum_range_succ]
    rw [← e₁.trans e₀.length]
    have l := ih (by omega)
    unfold Session.elapsed at l
    rw [← l]
    simp only [key]
    ring

theorem delay (c : Fin n) (a : t ≤ len d k + 1) :
    f.time (key (z,d) k,max (cut d k)
      (min (cut d k+t) (first (z,d) k (e c).val))) - f.time (key (z,d) k,cut d k) =
      (x.session e).delay (cut d k) t c := by
  induction t with
  | zero => simp [Session.delay]
  | succ t ih =>
    have m := q.upper
    rw [q.add] at m
    have b : cut d k+t < stop z.1.1 (d.2 k).1 := by omega
    obtain ⟨_,_,e₀⟩ := u.point (b.trans_le (v.limit q.page))
    have l := q.lower.trans (Nat.le_add_right _ t)
    have e₁ := v.duration _ q.page _ l b
    have u₀ := ih (by omega)
    unfold Session.delay at u₀ ⊢
    rw [sum_range_succ,← u₀]
    by_cases g : (x.session e).group (cut d k+t) c
    · have h := (v.member _ q.page _ l b c).mp ((e₀.area c).mpr g)
      change first (z,d) k (e c).val ≤ _ at h
      rw [ite_eq_left g,add_zero,min_eq_right h,min_eq_right (h.trans (by omega))]
    · have h := mt ((e₀.area c).mp ∘ (v.member _ q.page _ l b c).mpr) g
      change ¬ first (z,d) k (e c).val ≤ _ at h
      rw [ite_eq_right g,min_eq_left (by omega),min_eq_left (by omega),
        max_eq_right (by omega),max_eq_right (by omega),← Nat.add_assoc,← e₁.trans e₀.length]
      simp only [key]
      ring

end Source
end

/-! Difference of accumulated field values is precisely the shear increment. At the pivot use the unit value, including in characteristic two. -/
section
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}

section
open Replace.Streak
namespace Source
variable (v : Source f x e s z)
  (u : Prepared x e r α π p s P₀ A₀ A Z W) (q : Slice z.1.1 d k)

include v q

theorem pivot_at : f.pin (key (z,d) k) = (x.flags (cut d k)).1 :=
  (v.pivot _ q.page).trans ((v.pin _ q.page _ q.lower
    (by have := q.add;have := q.upper;omega)).symm)

theorem change (j : Fin n) (h : f.pin (key (z,d) k) = (e j).val) (b : c ≠ j)
    (a : t ≤ len d k + 1) :
    f.sum ((key (z,d) k,(e c).val),cut d k+t) - f.sum ((key (z,d) k,(e c).val),cut d k) =
      ∑ i ∈ range t, Wedge.offset j ((x.archive e).col (cut d k+i)) c := by
  induction t with
  | zero => simp
  | succ t ih =>
    have m := q.upper
    rw [q.add] at m
    have r := v.add _ q.page _ (q.lower.trans (Nat.le_add_right _ t)) (by omega) c
      (fun g => b (e.injective (Fin.ext (g.trans h))))
    rw [sum_range_succ,← ih (by omega),Wedge.offset,← r,← Nat.add_assoc]
    simp [Skew.axis,b.symm,key]

theorem value (a : SameKey (x.archive e) (cut d k) (len d k) c) (i : Fin n) :
    f.field (z,d) k (e i).val =
      Replace.Streak.merge c (fun r => (x.archive e).col (cut d k+r)) (len d k+1) i := by
  have b := a.pin 0 (Nat.zero_le _)
  rw [Nat.add_zero] at b
  have h : f.pin (key (z,d) k) = (e c).val := (v.pivot_at q).trans b
  rw [Access.field]
  by_cases l : i = c
  · subst i
    rw [ite_eq_left h.symm]
    exact (intact (fun j w => a.unit _ (Nat.le_of_lt_succ w))).symm
  rw [ite_eq_right (fun g => l (e.injective (Fin.ext (g.trans h)))),q.add,
    v.change q c h l le_rfl,Replace.Streak.merge]
  simp [Skew.axis,Ne.symm l]

end Source
end

/-! The computed flags and old physical coordinates implement each merged directive, including padding outside the allocated width. -/
section

def axes (v : Source f x e s z) (d : Table) : Fin n ≃ Fin (f.job (z,d)).width :=
  e.trans (finCongr v.size.symm)

theorem flags (b : k < d.1) : (f.job (z,d)).flags k = f.flag (z,d) k :=
  tab_in _ _ b

namespace Source
variable (v : Source f x e s z)
include v

theorem old (u : Prepared x e r α π p s P₀ A₀ A Z W)
    (g : Exact z.1.1 d) (b : k < d.1) :
    ∃ c, PackedOld (x.archive e) (cut d k) (len d k) c
      ((f.job (z,d)).archive (axes v d)) k := by
  have q := g.walk k b
  obtain ⟨c,a⟩ := v.toOutline.shared u q
  refine ⟨c,a,b,fun _ => rfl,?_,?_⟩
  · change ((f.job (z,d)).flags k).1 = (e c).val
    rw [flags b]
    have r := a.pin 0 (Nat.zero_le _)
    rw [Nat.add_zero] at r
    exact (v.pivot_at q).trans r
  intro i
  change Replace.rows (f.job (z,d)).1 k (e i).val = _
  have l := (e i).isLt.trans_eq v.size.symm
  refine (rectangle_in (f.job (z,d)).1.2.2 b l).trans ?_
  change rectangle d.1 (width z.1.1) (f.field (z,d)) k (e i).val = _
  rw [rectangle_in _ b l]
  exact v.value q a i

theorem area (g : Exact z.1.1 d) (b : k < d.1) :
    ((f.job (z,d)).flags k).2.2.2.2 = (x.flags (cut d k+len d k)).2.2.2.2 := by
  have q := g.walk k b
  have m := q.upper
  rw [q.add] at m
  rw [flags b]
  funext i
  change tab false (width z.1.1) (fun i => decide
    (enter z.1.1 (d.2 k).1 i < cut d (k+1))) i = _
  by_cases r : i < x.width
  · rw [tab_in _ _ (r.trans_eq v.size.symm)]
    obtain ⟨a,j⟩ := e.surjective ⟨i,r⟩
    have r₀ : (e a).val = i := congrArg Fin.val j
    rw [← r₀]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    have z := v.member _ q.page _ (q.lower.trans (Nat.le_add_right _ (len d k)))
      (by omega) a
    refine Iff.trans ?_ z.symm
    rw [q.add,← Nat.add_assoc]
    exact Nat.lt_succ_iff
  have y := v.limit q.page
  rw [v.pad _ (by omega) _ (by omega),v.size]
  simp [tab,r]

end Source

end

end

end

end NR53.Postorder.Split
