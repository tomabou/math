import NR53.TileSlices

/-! The compressed contact request samples the last mask of each interval. The replacement column is normalized at the unchanged pivot. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Contacts.Remap.Runs
open Finset Nested Postorder Postorder.Split PartialMove Elim
variable {F : Type} [Field F] [DecidableEq F]
  {x : Work F} {d : Table} {a b i j k m n o r t : ℕ}
  {ι : Type*} {δ σ : ℝ} {T : ι → ℝ}

section

abbrev Folder (F : Type) := Work F × Table
abbrev Notes (F : Type) := Folder F × Pages.Book F

def logbook (x : Work F) (d : Table) : Notes F := ((x,d),Pages.sums x.1)
def rankAt (x : Work F) (d : Table) (k : ℕ) := x.pin (tip d k)

def vector (z : Notes F) (k i : ℕ) : F :=
  let d := z.1.2
  if i = rankAt z.1.1 d k then 1 else
    (z.2 (cut d (k+1)) i).2 - (z.2 (cut d k) i).2

def sampled (z : Notes F) : Work F :=
  let x := z.1.1
  let d := z.1.2
  let f : Mem Replace.Directive := tab (0,fun _ => 0,0,0,fun _ => false) d.1
    (fun k => x.flags (tip d k))
  (((d.1,(x.width,f),rectangle d.1 x.width (vector z)),x.1.2),x.2)

def fold (x : Work F) (d : Table) := sampled (logbook x d)

structure Valid (x : Work F) (d : Table) : Prop where
  blocks : Blocks x.count x.pin d
  sound : x.1.shape.Sound
  pos : ∀ i < x.width, x.pos i = i
  label : ∀ i < x.width, x.label i = i
  size : x.d ≤ x.width
  row : ∀ i < x.width, x.side i = true → i < x.d
  unit : ∀ o < x.count, x.1.1.2.2 o (x.pin o) = 1

theorem width : (fold x d).width = x.width := rfl
theorem flags (h : k < d.1) : (fold x d).flags k = x.flags (tip d k) :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) (fun k => x.flags (tip d k)) h
theorem pin (h : k < d.1) : (fold x d).pin k = rankAt x d k := congrArg Prod.fst (flags h)

theorem area_iff (h : k < x.count) : i ∈ x.1.shape.area k ↔
    i < x.width ∧ (x.flags k).2.2.2.2 i = true := by
  rw [Grove.area,mem_filter,mem_range]
  change i < x.width ∧ tab (fun _ => false) x.count (fun i => (x.flags i).2.2.2.2) k i = true ↔ _
  rw [tab_in _ _ h]

theorem mask (h : k < d.1) (u : tip d k < x.count) :
    (fold x d).1.shape.area k = x.1.shape.area (tip d k) := by
  ext i
  rw [area_iff (x:=fold x d) h,area_iff u,flags h,width]

theorem has (h : k < x.count) (z : x.1.shape.Sound) : x.pin k ∈ x.1.shape.area k := by
  have t := z.has k h
  have q : x.1.shape.pin k = x.pin k := tab_in 0 x.pin h
  rwa [q] at t

namespace Valid
variable (g : Valid x d)
include g

theorem address (h : o < x.count) : x.pin o < x.width := (area_iff h |>.mp (has h g.sound)).1

theorem placed (h : k < d.1) : rankAt x d k < x.width := g.address (g.blocks.room h)

theorem nested (h : k < d.1) (l : cut d k ≤ a) (v : a ≤ b) (u : b < cut d (k+1)) :
    x.1.shape.area a ⊆ x.1.shape.area b := by
  have y := u.trans_le (g.blocks.upper h)
  have e := (g.blocks.same k h a l (v.trans_lt u)).trans
    (g.blocks.same k h b (l.trans v) u).symm
  exact g.sound.up v y (has (v.trans_lt y) g.sound) (e.symm ▸ has y g.sound)

theorem folded : (fold x d).1.shape.Sound := by
  constructor
  · intro k h
    change k < d.1 at h
    have q : (fold x d).1.shape.pin k = (fold x d).pin k := tab_in 0 (fold x d).pin h
    rw [q,pin h,mask h (g.blocks.room h)]
    exact has (g.blocks.room h) g.sound
  intro a b u v
  change b < d.1 at v
  rw [mask v (g.blocks.room v),mask (u.trans_lt v) (g.blocks.room (u.trans_lt v))]
  apply g.sound.ordered _ _ _ (g.blocks.room v)
  exact Nat.sub_le_sub_right (g.blocks.mono (Nat.succ_le_succ u) v) _

end Valid

end

/-! The factor of a repeated-pivot update on a prefix is obtained by two scalar prefix reads. Its pivot coordinate stays zero. -/
section

def gain (z : Notes F) (k o i : ℕ) : F :=
  if i = rankAt z.1.1 z.1.2 k then 0 else (z.2 (cut z.1.2 k) i).2 - (z.2 o i).2

theorem neutral (z : Notes F) : gain z k o (rankAt z.1.1 z.1.2 k) = 0 := by simp [gain]

namespace Valid
variable (g : Valid x d)
include g

theorem increment (h : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1)) (a : i < x.width) :
    gain (logbook x d) k (o+1) i = gain (logbook x d) k o i + x.factors o i := by
  have b := u.trans_le (g.blocks.upper h)
  have e : x.pin o = rankAt x d k := g.blocks.same k h o l u
  have v : x.1.1.2.2 o (rankAt x d k) = 1 := e ▸ g.unit _ b
  rw [Work.factors,tab_in _ _ (a.trans_le x.wide),Work.coeff,g.label _ a,e]
  by_cases y : i = rankAt x d k
  · simp [gain,logbook,y,v]
  have f := Pages.at_next (x:=x.1) b (⟨i,a⟩ : Fin x.width)
  simp only at f
  simp only [gain,logbook,y,↓reduceIte,f]
  ring

theorem packed_factor (h : k < d.1) (a : i < x.width) :
    (fold x d).factors k i = gain (logbook x d) k (cut d (k+1)) i := by
  rw [Work.factors,tab_in _ _ (a.trans_le (fold x d).wide),Work.coeff,pin h]
  change (if x.label i = rankAt x d k then (1:F) else 0) -
    rectangle d.1 x.width (vector (logbook x d)) k (x.label i) = _
  rw [g.label _ a,rectangle_in _ h a]
  by_cases y : i = rankAt x d k <;> simp [vector,gain,logbook,y]

theorem ready : Batch.Ready (fold x d).input := by
  apply Work.ready
  intro k h
  change k < d.1 at h
  rw [pin h]
  change x.pos (rankAt x d k) < _
  rw [g.pos _ (g.placed h)]
  exact (g.placed h).trans_le (fold x d).wide

end Valid

end

/-! On an interval the pivot row or column stays unchanged. Consequently the sum of the factors reproduces all intermediate matrices. -/
section

theorem row_step (b : o < x.count) (h : x.side (x.pin o) = true) :
    x.atStep (o+1) i j = x.atStep o i j + x.factors o i * x.atStep o (x.pos (x.pin o)) j := by
  change PartialMove.change (x.tasks o) (x.atStep o) i j = _
  rw [Work.tasks,tab_in _ _ b,Work.item,ite_eq_left h,row_eq,mul_one]

theorem col_step (b : o < x.count) (h : x.side (x.pin o) = false) :
    x.atStep (o+1) i j = x.atStep o i j + x.atStep o i (x.pos (x.pin o)) * x.factors o j := by
  change PartialMove.change (x.tasks o) (x.atStep o) i j = _
  rw [Work.tasks,tab_in _ _ b,Work.item,h]
  simp only [Bool.false_eq_true,↓reduceIte,col_eq,one_mul]

namespace Valid
variable (g : Valid x d)
include g

theorem sweeping_row (h : k < d.1) (p : x.side (rankAt x d k) = true)
    (l : cut d k ≤ o) (u : o ≤ cut d (k+1)) (a : i < x.width) :
    x.atStep o i j = x.atStep (cut d k) i j +
      gain (logbook x d) k o i * x.atStep (cut d k) (rankAt x d k) j := by
  induction o,l using Nat.le_induction generalizing i with
  | base => simp [gain,logbook]
  | succ o l ih =>
    have t : o < cut d (k+1) := u
    have r : x.pin o = rankAt x d k := g.blocks.same k h o l t
    have b := t.trans_le (g.blocks.upper h)
    have w := g.placed h
    rw [row_step b (r.symm ▸ p),r,g.pos _ w,ih t.le a,ih t.le w,g.increment h l t a]
    have q : gain (logbook x d) k o (rankAt x d k) = 0 := neutral _
    rw [q,zero_mul,add_zero]
    ring

theorem sweeping_col (h : k < d.1) (p : x.side (rankAt x d k) = false)
    (l : cut d k ≤ o) (u : o ≤ cut d (k+1)) (a : j < x.width) :
    x.atStep o i j = x.atStep (cut d k) i j +
      x.atStep (cut d k) i (rankAt x d k) * gain (logbook x d) k o j := by
  induction o,l using Nat.le_induction generalizing j with
  | base => simp [gain,logbook]
  | succ o l ih =>
    have t : o < cut d (k+1) := u
    have r : x.pin o = rankAt x d k := g.blocks.same k h o l t
    have b := t.trans_le (g.blocks.upper h)
    have w := g.placed h
    rw [col_step b (r.symm ▸ p),r,g.pos _ w,ih t.le a,ih t.le w,g.increment h l t a]
    have q : gain (logbook x d) k o (rankAt x d k) = 0 := neutral _
    rw [q,mul_zero,add_zero]
    ring

end Valid

end

/-! The sampled computation agrees with the original physical contact matrix at every interval boundary, including the root. -/
namespace Valid
variable (g : Valid x d)

include g

theorem agrees (b : k ≤ d.1) (w : i < x.d) (u : j < x.width) :
    (fold x d).atStep k i j = x.atStep (cut d k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [g.blocks.zero]
    change (fold x d).view i j = x.view i j
    rw [Work.view,Work.view,rectangle_in _ (w.trans_le (fold x d).rows)
      (u.trans_le (fold x d).wide),rectangle_in _ (w.trans_le x.rows) (u.trans_le x.wide)]
    rfl
  | succ k ih =>
    have h : k < d.1 := b
    have v := g.placed h
    have q : (fold x d).pos (rankAt x d k) = rankAt x d k := g.pos _ v
    have y := g.blocks.step k h
    have a := w.trans_le g.size
    cases e : x.side (rankAt x d k) with
    | true =>
      have r : (fold x d).side ((fold x d).pin k) = true := by rw [pin h]; exact e
      rw [row_step (x:=fold x d) h r,pin h,q,ih h.le w u,ih h.le (g.row _ v e) u,
        g.packed_factor h a]
      exact (g.sweeping_row h e y.le le_rfl a).symm
    | false =>
      have r : (fold x d).side ((fold x d).pin k) = false := by rw [pin h]; exact e
      rw [col_step (x:=fold x d) h r,pin h,q,ih h.le w u,ih h.le w v,g.packed_factor h u]
      exact (g.sweeping_col h e y.le le_rfl u).symm

end Valid

/-! Recover the original first common node by a maximum of two entry times and the lower endpoint. The artificial root is handled separately. -/
section

def firstSlot (z : Notes F) (k i j : ℕ) :=
  let d := z.1.2
  let t := cut d (k+1)
  if k < d.1 then max (cut d k) (max (z.2 t i).1 (z.2 t j).1)
  else z.1.1.count

namespace Valid
variable (g : Valid x d)
include g

theorem present (h : k < d.1) (l : cut d k ≤ o) (u : o < cut d (k+1))
    (a : i < x.width) :
    i ∈ x.1.shape.area o ↔ (Pages.sums x.1 (cut d (k+1)) i).1 ≤ o := by
  rw [Pages.absent_before (x:=x.1) u (g.blocks.upper h) (⟨i,a⟩ : Fin x.width)]
  constructor
  · intro e s t v
    exact ((area_iff (v.trans_le (g.blocks.upper h))).mp (g.nested h l t v e)).2
  intro e
  exact (area_iff (u.trans_le (g.blocks.upper h))).mpr ⟨a,e _ le_rfl u⟩

theorem avoid (q : (fold x d).1.shape.First k i j) (u : o < cut d k)
    (v : i ∈ x.1.shape.area o) (w : j ∈ x.1.shape.area o) : False := by
  have e : k ≤ d.1 := q.bound
  obtain ⟨s,b,l,t⟩ := g.blocks.inside (u.trans_le (g.blocks.upper e))
  have y : s < k := lt_of_not_ge fun r => u.not_ge ((g.blocks.mono r b.le).trans l)
  have h := g.blocks.next b
  have z := g.nested b l (show o ≤ tip d s by omega) (by omega)
  rw [← mask b (g.blocks.room b)] at z
  exact q.before s y (z v) (z w)

theorem first_inside (q : (fold x d).1.shape.First k i j) (h : k < d.1)
    (a : i < x.width) (b : j < x.width) :
    let u := firstSlot (logbook x d) k i j
    cut d k ≤ u ∧ u < cut d (k+1) ∧ x.1.shape.First u i j := by
  let u := firstSlot (logbook x d) k i j
  have e (o) (l : cut d k ≤ o) (t : o < cut d (k+1)) :
      u ≤ o ↔ i ∈ x.1.shape.area o ∧ j ∈ x.1.shape.area o := by
    simp only [u,firstSlot,logbook,h,↓reduceIte,max_le_iff,l,true_and,
      g.present h l t a,g.present h l t b]
  have c : (fold x d).1.shape.count = d.1 := rfl
  have y := (q.left.resolve_left (h.ne ∘ (·.trans c))).2
  have w := (q.right.resolve_left (h.ne ∘ (·.trans c))).2
  rw [mask h (g.blocks.room h)] at y w
  have n₀ := g.blocks.next h
  have r := (e _ (g.blocks.lower h) (by omega)).mpr ⟨y,w⟩
  have t : u < cut d (k+1) := by omega
  have l : cut d k ≤ u := by
    simp only [u,firstSlot,logbook,h,↓reduceIte]; exact le_max_left _ _
  have p := (e u l t).mp le_rfl
  have z := t.trans_le (g.blocks.upper h)
  refine ⟨l,t,.inr ⟨z,p.1⟩,.inr ⟨z,p.2⟩,?_⟩
  intro o s f b
  rcases lt_or_ge o (cut d k) with v|v
  · exact g.avoid q v f b
  exact s.not_ge ((e o v (s.trans t)).mpr ⟨f,b⟩)

theorem first_root (q : (fold x d).1.shape.First d.1 i j) :
    x.1.shape.First x.count i j :=
  ⟨.inl rfl,.inl rfl,fun _ h => g.avoid q (h.trans_eq g.blocks.last.symm)⟩

end Valid

end

/-! Read the compressed first common slot and its matrix entry from the rank-indexed contact computation. -/
section

def lines (x : Work F) := PartialMove.result x.size x.span x.view x.tasks
abbrev Feed (F : Type) := Notes F × Grove.Page F × PartialMove.Pair F
def loadPage (x : Work F) (d : Table) : Feed F :=
  (logbook x d,Grove.page (fold x d).input,lines (fold x d))

def compressedAt (z : Feed F) (i j : ℕ) := Grove.tag z.2.1 i j
def base (z : Feed F) (k i j : ℕ) :=
  z.2.1.2.2.2 (Batch.tags z.2.1.1 k) i j

namespace Valid
variable (g : Valid x d)
include g

theorem lookup (a : i < x.d) (b : j < x.width)
    (q : (fold x d).1.shape.First k i j) :
    compressedAt (loadPage x d) i j = k ∧
    base (loadPage x d) k i j = (fold x d).atStep k i j := by
  have t := Work.ranks g.folded
  have w : i < (fold x d).size := a.trans_le (fold x d).rows
  have z : j < (fold x d).span := b.trans_le (fold x d).wide
  let e := Equiv.refl (Fin (fold x d).width)
  have u := Work.listed (x:=fold x d) (e:=e) (i:=⟨i,a.trans_le g.size⟩)
    (g.label _ (a.trans_le g.size)) (w.trans_le (fold x d).long)
  have v := Work.listed (x:=fold x d) (e:=e) (i:=⟨j,b⟩) (g.label _ b) z
  exact ⟨t.meet_slot w z u v q,t.entry w z u v q g.ready⟩

theorem fact :
    Factors (fold x d).view (fold x d).tasks 0 (fold x d).size (fold x d).span
      (lines (fold x d)) := PartialMove.computed ((fold x d).pos_size.trans_le (fold x d).long)
        g.ready.known

theorem saved_row (h : k < d.1) (p : x.side (rankAt x d k) = true) (b : j < x.width) :
    (lines (fold x d)).2 k j = (fold x d).atStep k (rankAt x d k) j := by
  have r := g.fact.row k (h.trans (fold x d).before) j (b.trans_le (fold x d).wide)
  rw [zero_add,Work.tasks,tab_in _ _ (show k < (fold x d).count from h),Work.item,pin h] at r
  have w : (fold x d).side (rankAt x d k) = true := p
  have v : (fold x d).pos (rankAt x d k) = rankAt x d k := g.pos _ (g.placed h)
  rw [ite_eq_left w,v] at r
  simpa [cov,byRow,factor,Work.atStep,Work.tasks] using r

theorem saved_col (h : k < d.1) (p : x.side (rankAt x d k) = false) (a : i < x.width) :
    (lines (fold x d)).1 k i = (fold x d).atStep k i (rankAt x d k) := by
  have r := g.fact.col k (h.trans (fold x d).before) i (a.trans_le (fold x d).wide)
  rw [zero_add,Work.tasks,tab_in _ _ (show k < (fold x d).count from h),Work.item,pin h] at r
  have w : (fold x d).side (rankAt x d k) ≠ true := Bool.eq_false_iff.mp p
  have v : (fold x d).pos (rankAt x d k) = rankAt x d k := g.pos _ (g.placed h)
  rw [ite_eq_right w,v] at r
  simpa [vec,byCol,factor,Work.atStep,Work.tasks] using r

end Valid

end

/-! A single query identifies the uncompressed node and its value just before formation. It reads a pivot line only on a genuine run. -/
section

def corrected (z : Feed F) (k o i j : ℕ) :=
  let f := base z k i j
  if k < z.1.1.2.1 then
    if z.1.1.1.side (rankAt z.1.1.1 z.1.1.2 k) then f + gain z.1 k o i * z.2.2.2 k j
    else f + z.2.2.1 k i * gain z.1 k o j
  else f

def chooseCell (z : Feed F) (k i j : ℕ) : ℕ × F :=
  let o := firstSlot z.1 k i j
  (o,corrected z k o i j)

def pick (z : Feed F) (i j : ℕ) := chooseCell z (compressedAt z i j) i j

namespace Valid
variable (g : Valid x d)
include g

theorem original (a : i < x.d) (b : j < x.width)
    (q : (fold x d).1.shape.First k i j) :
    let z := loadPage x d
    let w := chooseCell z k i j
    x.1.shape.First w.1 i j ∧ w.2 = x.atStep w.1 i j := by
  have v : k ≤ d.1 := q.bound
  have c := (g.lookup a b q).2.trans (g.agrees v a b)
  let z := loadPage x d
  let u := firstSlot (logbook x d) k i j
  change x.1.shape.First u i j ∧ corrected z k u i j = x.atStep u i j
  rcases v.eq_or_lt with rfl|h
  · have w : u = x.count := by simp [u,firstSlot,logbook]
    rw [w]
    refine ⟨g.first_root q,?_⟩
    have t : ¬ d.1 < z.1.1.2.1 := lt_irrefl _
    rw [corrected,ite_eq_right t,c,g.blocks.last]
  obtain ⟨l,t,f⟩ := g.first_inside q h (a.trans_le g.size) b
  refine ⟨f,?_⟩
  have s : k < z.1.1.2.1 := h
  rw [corrected,ite_eq_left s,c]
  change (if x.side (rankAt x d k) then
    x.atStep (cut d k) i j + gain (logbook x d) k u i * (lines (fold x d)).2 k j else
    x.atStep (cut d k) i j + (lines (fold x d)).1 k i * gain (logbook x d) k u j) = _
  cases e : x.side (rankAt x d k) with
  | true =>
    rw [ite_eq_left rfl,g.saved_row h e b,g.agrees h.le (g.row _ (g.placed h) e) b]
    exact (g.sweeping_row h e l t.le (a.trans_le g.size)).symm
  | false =>
    rw [ite_eq_right Bool.false_ne_true,g.saved_col h e (a.trans_le g.size),g.agrees h.le a (g.placed h)]
    exact (g.sweeping_col h e l t.le b).symm

theorem at_pick (a : i < x.d) (b : j < x.width) :
    let w := pick (loadPage x d) i j
    x.1.shape.First w.1 i j ∧ w.2 = x.atStep w.1 i j := by
  obtain ⟨k,q⟩ := (fold x d).1.shape.exists_first i j
  dsimp only [pick]
  rw [(g.lookup a b q).1]
  exact g.original a b q

end Valid

end

/-! Scalar instructions for converting compressed addresses, retrieving prefix coefficients, and reading the contact entries. -/
section
variable {X : Type} {z : X → Notes F} {y : X → Feed F} {u : X → Work F}
  {r₀ : X → Table} {b₀ k₀ i₀ j₀ o₀ : X → ℕ}

theorem fixed_tip (s : Fixed F r₀) (e : Fixed F k₀) :
    Fixed F (fun j => tip (r₀ j) (k₀ j)) :=
  (s.snd.get (e.inc (.num 1))).snd.dec (.num 1)

theorem fixed_max (l : Fixed F i₀) (r : Fixed F j₀) :
    Fixed F (fun j => max (i₀ j) (j₀ j)) :=
  ((l.lt r).by_test r l).congr fun _ => by split <;> omega

end

end NR53.Contacts.Remap.Runs
