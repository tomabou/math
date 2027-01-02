import NR53.ReserveSweep
import NR53.FrontSpec
import NR53.DelayedChronology

/-! The reported key is a real minimizing contact even on ties. A zero minimum occurs exactly for the empty answer. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}

structure Best (a : Reply) (f : ℕ → ℕ) : Prop where
  found : a.1.1 ≠ 0 → occurs a.2 a.1.2 ∧ f a.1.2 = a.1.1
  least : ∀ j, occurs a.2 j → 0 < a.1.1 ∧ a.1.1 ≤ f j

theorem Best.add {a : Reply} (b : Best a f) (i : ℕ) : Best (record a i (f i)) f := by
  by_cases h : f i = 0
  · rwa [record,ite_eq_left h]
  have t := Nat.pos_of_ne_zero h
  have l : Best ((f i,i),pushId i a.2) f ↔
      ∀ j, occurs a.2 j → f i ≤ f j := by
    constructor
    · exact fun s j v => (s.least j (occurs_push.mpr (.inl v))).2
    intro g
    refine ⟨fun _ => ⟨occurs_push.mpr (.inr rfl),rfl⟩,fun j p => ⟨t,?_⟩⟩
    rcases occurs_push.mp p with e|e
    · exact g _ e
    · exact (congrArg f e).le
  rw [record,ite_eq_right h]
  split
  next e => exact l.mpr fun _ u => False.elim ((b.least _ u).1.ne e.symm)
  next e =>
    split
    next u => exact l.mpr fun _ v => u.le.trans (b.least _ v).2
    next u =>
      refine ⟨fun g => ⟨occurs_push.mpr (.inl (b.found g).1),(b.found g).2⟩,fun j p => ?_⟩
      rcases occurs_push.mp p with v|v
      · exact b.least j v
      exact ⟨Nat.pos_of_ne_zero e,(le_of_not_gt u).trans_eq (congrArg f v)⟩

theorem run_best (d : Ids) (f : ℕ → ℕ) (k : ℕ) : Best (run d f k) f := by
  induction k with
  | zero => exact ⟨fun h => False.elim (h rfl),fun _ h => by
      obtain ⟨j,t,_⟩ := h;exact False.elim (Nat.not_lt_zero j t)⟩
  | succ k ih => exact ih.add (d.2 k)

theorem sweep_best : Best (sweep d f) f := run_best ..

/-! P.24. The source is name zero. All other names address individual confirmed directions with a presence bit and two scalar indices. Invalid and not yet issued neighbors have score zero. -/
section

abbrev Stick (F : Type) := ℕ × ℕ × F
abbrev Pane (F : Type) := Data F × Front.Book F × Mem ℕ

def stamp (p : Pane F) (j : ℕ) :=
  if j = 0 then 1 else if j-1 < p.1.1.1 then
    if (p.2.1 (j-1)).1 then p.2.2 (j-1) else 0 else 0

def parent (p : Pane F) (j : ℕ) : Front.Card F :=
  ((0,stamp p j,false),j-1,(p.2.1 (j-1)).2)

def value (p : Pane F) (y : Stick F) (j : ℕ) : F :=
  read p.1 (parent p j) y.1 - y.2.2 * read p.1 (parent p j) y.2.1

def score (p : Pane F) (y : Stick F) (j : ℕ) : ℕ :=
  if value p y j = 0 then 0 else stamp p j

def ask (p : Pane F) (q : Index) (y : Stick F) (i : ℕ) : Reply :=
  sweep (q (i+1)).1 (score p y)

def unit (F : Type) [Field F] (i : ℕ) : Stick F := (i,i,0)

def adjust (p : Pane F) (i j k : ℕ) : Stick F :=
  (i,k,read p.1 (parent p j) i / read p.1 (parent p j) k)

variable {p : Pane F} {q : Index} {y : Stick F}

theorem ask_hits : occurs (ask p q y i).2 j ↔
    nearby q (i+1) j ∧ stamp p j ≠ 0 ∧ value p y j ≠ 0 := by
  unfold ask
  rw [sweep_occurs]
  change nearby q (i+1) j ∧ _ ↔ _
  by_cases e : value p y j = 0 <;> simp [score,e]

theorem ask_length : (ask p q y i).2.1 ≤ degree q (i+1) := sweep_length

theorem ask_min (e : occurs (ask p q y i).2 j) :
    0 < (ask p q y i).1.1 ∧ (ask p q y i).1.1 ≤ stamp p j := by
  have a := sweep_best.least _ e
  rwa [score,ite_eq_right (ask_hits.mp e).2.2] at a

theorem ask_first (e : (ask p q y i).1.1 ≠ 0) :
    occurs (ask p q y i).2 (ask p q y i).1.2 ∧ stamp p (ask p q y i).1.2 = (ask p q y i).1.1 := by
  obtain ⟨u,v⟩ := sweep_best.found e
  exact ⟨u,by rwa [score,ite_eq_right (ask_hits.mp u).2.2] at v⟩

end

/-! Physical interpretation of the book and the two-scalar probe. A timestamp equals zero exactly when the name is unavailable. -/
section
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}

section

def denotes (u : Stick F) (z : Fin n → F) :=
  ∃ a b : Fin n, u.1 = a.val ∧ u.2.1 = b.val ∧ z = axis F a - u.2.2 • axis F b

structure Current (R : Hubs D H) (p : Pane F) (L : Posted F (Fin n))
    (σ : Fin n → ℕ) : Prop where
  data : InputOK R p.1
  book : Stored p.2.1 L
  time : ∀ i, L.used i → p.2.2 i.val = σ i
  order : ∀ i, L.used i → 1 < σ i

theorem denotes_unit (a : Fin n) : denotes (unit F a.val) (axis F a) :=
  ⟨a,a,rfl,rfl,by simp [unit]⟩

theorem stamp_source : stamp p 0 = 1 := ite_eq_left rfl

theorem value_source (c : Current R p L σ) (v : denotes u z) : value p u 0 = z ⬝ᵥ D.c :=
  by
    obtain ⟨a,b,i,j,rfl⟩ := v
    rw [value,i,j,sub_dotProduct,smul_dotProduct,axis_dot,axis_dot]
    simp [Front.read,parent,stamp_source,c.data.input,smul_eq_mul]

namespace Current
variable (c : Current R p L σ)
include c

theorem stamp_used (h : L.used a) : stamp p (a.val+1) = σ a := by
  simp [stamp,c.data.length,a.isLt,(c.book.flag a).mpr h,c.time a h]

theorem stamp_ne (h : L.used a) : stamp p (a.val+1) ≠ 0 := by
  rw [c.stamp_used h];exact (Nat.zero_lt_one.trans (c.order _ h)).ne'

theorem stamp_inv (h : stamp p j ≠ 0) :
    j = 0 ∨ ∃ a, L.used a ∧ j = a.val+1 := by
  cases j with
  | zero => exact Or.inl rfl
  | succ j =>
    simp only [stamp,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,c.data.length] at h
    split at h
    next e =>
      split at h
      next q => exact .inr ⟨⟨j,e⟩,(c.book.flag _).mp q,rfl⟩
      · exact False.elim (h rfl)
    · exact False.elim (h rfl)

end Current

end

/-! The sparse probes and the old stored directions produce the same scalar as the alternating form. Every nonzero timestamp yields an actual notice. -/
namespace Current
variable (c : Current R p L σ)

include c

theorem read_source (b : Fin n) : Front.read p.1 (parent p 0) b.val = D.c b := by
  simp [Front.read,parent,stamp_source,c.data.input]

theorem read_used (h : L.used a) (b : Fin n) :
    Front.read p.1 (parent p (a.val+1)) b.val = (D.B *ᵥ L.v a) b := by
  obtain ⟨k,v,e⟩ := c.book.matchV _ h
  have g := c.order _ h
  simp only [Front.read,parent,c.stamp_used h,ite_eq_right (by omega : σ a ≠ 0),ite_eq_right g.ne',
    Nat.add_sub_cancel,Front.row,v,c.data.mat,e,mulVec_sub,mulVec_smul]
  change _ = D.B b ⬝ᵥ axis F a - _ * (D.B b ⬝ᵥ axis F k)
  rw [dot_axis,dot_axis]

theorem value_used (h : L.used a) (v : denotes u z) :
    value p u (a.val+1) = z ⬝ᵥ D.B *ᵥ L.v a := by
  obtain ⟨i,l,v,w,rfl⟩ := v
  rw [value,v,w,c.read_used h,c.read_used h,sub_dotProduct,smul_dotProduct,
    axis_dot,axis_dot,smul_eq_mul]

theorem notice_of (h : stamp p j ≠ 0) :
    Notice D L σ (stamp p j) (fun i => Front.read p.1 (parent p j) i.val) := by
  rcases c.stamp_inv h with rfl|⟨a,e,rfl⟩
  · exact .inl ⟨stamp_source,funext c.read_source⟩
  · exact .inr ⟨a,e,(c.stamp_used e).symm,funext (c.read_used e)⟩

omit c in
theorem axis_value (b : Fin n) (j : ℕ) :
    value p (unit F b.val) j = Front.read p.1 (parent p j) b.val := by
  simp [value,unit]

end Current

/-! The adjacency sweep neither drops a nonzero contact nor fabricates one. The same rule handles program names outside the input range. -/
section

structure Covers (D : Family F (Fin n) U) (q : Index) (L : Posted F (Fin n))
    (a : Fin n) (z : Fin n → F) : Prop where
  base : z ⬝ᵥ D.c ≠ 0 → nearby q (a.val+1) 0
  used : ∀ i, L.used i → z ⬝ᵥ D.B *ᵥ L.v i ≠ 0 → nearby q (a.val+1) (i.val+1)

namespace Current
variable (c : Current R p L σ) (v : denotes u z) (w : Covers D q L a z)
include c v w

theorem from_base :
    occurs (ask p q u a.val).2 0 ↔ z ⬝ᵥ D.c ≠ 0 := by
  rw [ask_hits,value_source c v]
  exact ⟨fun h => h.2.2,fun e => ⟨w.base e,by rw [stamp_source];decide,e⟩⟩

theorem from_used :
    occurs (ask p q u a.val).2 (b.val+1) ↔ L.used b ∧ z ⬝ᵥ D.B *ᵥ L.v b ≠ 0 := by
  rw [ask_hits]
  constructor
  · rintro ⟨_,h,t⟩
    obtain e|⟨i,g,y⟩ := c.stamp_inv h
    · exact (Nat.succ_ne_zero _ e).elim
    have m : b = i := Fin.ext (Nat.succ.inj y)
    subst i
    exact ⟨g,by rwa [← c.value_used g v]⟩
  · rintro ⟨h,t⟩
    exact ⟨w.used b h t,c.stamp_ne h,by rwa [c.value_used h v]⟩

theorem complete (r : Notice D L σ t y) (a' : z ⬝ᵥ y ≠ 0) :
    0 < (ask p q u a.val).1.1 ∧ (ask p q u a.val).1.1 ≤ t := by
  rcases r with ⟨rfl,rfl⟩|⟨b,h,rfl,rfl⟩
  · simpa only [stamp_source] using ask_min ((c.from_base v w).mpr a')
  · simpa only [c.stamp_used h] using ask_min ((c.from_used v w).mpr ⟨h,a'⟩)

end Current

end

end

end NR53.Reserve
