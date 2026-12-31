import NR53.Preimages
import NR53.EnumLabels
import NR53.LabelCode

/-! Enumerate exactly a prescribed class of axes in one pass. Store an inverse address using one write per selected position. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset

section
variable {F : Type} [Field F]
  {n : ℕ} {l t : Ids} {P Q : Fin n → Prop}

section

structure Listed (l : Ids) (P : Fin n → Prop) : Prop where
  good : ∀ j < l.1, ∃ i : Fin n, i.val = l.2 j ∧ P i
  unique : ∀ j < l.1, ∀ k < l.1, l.2 j = l.2 k → j = k
  full : ∀ i, P i → ∃ j < l.1, l.2 j = i.val

theorem listed (g : ℕ → Bool) (h : ∀ i : Fin n, g i.val = true ↔ P i) :
    Listed (enumerate g n) P := by
  have l := enumerate_spec g n
  refine ⟨fun j t => ?_,l.inject,fun i u => l.all _ i.isLt ((h _).mpr u)⟩
  exact ⟨⟨_,(l.valid j t).1⟩,rfl,(h _).mp (l.valid j t).2⟩

def back (l : Ids) := Refine.last l.2 l.1

namespace Listed
variable (a : Listed l P)

def atId (j : Fin l.1) : Fin n := ⟨l.2 j.val,by
  obtain ⟨i,u,_⟩ := a.good _ j.isLt
  exact u ▸ i.isLt⟩

theorem label (j : Fin l.1) : (a.atId j).val = l.2 j.val := rfl

theorem hit (j : Fin l.1) : P (a.atId j) := by
  obtain ⟨i,u,t⟩ := a.good _ j.isLt
  exact (Fin.ext u : i = a.atId j) ▸ t

theorem inj : Function.Injective a.atId := by
  intro i j e
  exact Fin.ext (a.unique _ i.isLt _ j.isLt (congrArg Fin.val e))

include a in
theorem le : l.1 ≤ n := by
  simpa using Fintype.card_le_of_injective _ a.inj

theorem onto (i : Fin n) (s : P i) : ∃ j, a.atId j = i := by
  obtain ⟨j,t,u⟩ := a.full i s
  exact ⟨⟨j,t⟩,Fin.ext u⟩

theorem location (j : Fin l.1) : back l (a.atId j).val = j.val :=
  have v := Refine.last_mem l.2 j.isLt
  a.unique _ v.1 _ j.isLt v.2

include a
theorem address {i : Fin n} (s : P i) : back l i.val < l.1 ∧ l.2 (back l i.val) = i.val := by
  obtain ⟨j,rfl⟩ := a.onto i s
  rw [a.location]
  exact ⟨j.isLt,rfl⟩

theorem replace (h : ∀ i, P i ↔ Q i) : Listed l Q := by
  refine ⟨?_,a.unique,fun i v => a.full i ((h _).mpr v)⟩
  intro j e
  exact (a.good j e).imp fun i g => ⟨g.1,(h _).mp g.2⟩

end Listed

end

/-! Concatenate two disjoint classes without leaving holes in the coordinate array. -/
def cat (l t : Ids) : Ids :=
  (l.1+t.1,tab 0 (l.1+t.1) fun i => if i < l.1 then l.2 i else t.2 (i-l.1))

theorem cat_left {i : ℕ} (h : i < l.1) : (cat l t).2 i = l.2 i := by
  simp [cat,h,h.trans_le (Nat.le_add_right _ t.1)]

theorem cat_right {i : ℕ} (h : i < t.1) : (cat l t).2 (l.1+i) = t.2 i := by
  simp [cat,h]

theorem Listed.cat (a : Listed l P) (b : Listed t Q) (g : ∀ i, P i → Q i → False) :
    Listed (cat l t) (fun i => P i ∨ Q i) := by
  have d (i j : ℕ) (m : i < l.1) (v : j < t.1) : l.2 i ≠ t.2 j := by
    obtain ⟨x,e,p⟩ := a.good _ m
    obtain ⟨y,f,q⟩ := b.good _ v
    intro k
    exact g _ p ((Fin.ext (f.trans (k.symm.trans e.symm)) : y = x) ▸ q)
  have h {i} (hi : i < (Packing.cat l t).1) (e : ¬i < l.1) :
      i - l.1 < t.1 ∧ (Packing.cat l t).2 i = t.2 (i-l.1) := by
    change i < l.1+t.1 at hi
    exact ⟨by omega,by simp [Packing.cat,e,hi]⟩
  constructor
  · intro j e
    by_cases u : j < l.1
    · rw [cat_left u]
      exact (a.good _ u).imp fun _ k => ⟨k.1,.inl k.2⟩
    rw [(h e u).2]
    exact (b.good _ (h e u).1).imp fun _ k => ⟨k.1,.inr k.2⟩
  · intro i m j v e
    by_cases w : i < l.1
    · rw [cat_left w] at e
      by_cases q : j < l.1
      · rw [cat_left q] at e
        exact a.unique _ w _ q e
      rw [(h v q).2] at e
      exact (d _ _ w (h v q).1 e).elim
    rw [(h m w).2] at e
    by_cases q : j < l.1
    · rw [cat_left q] at e
      exact (d _ _ q (h m w).1 e.symm).elim
    rw [(h v q).2] at e
    have u := b.unique _ (h m w).1 _ (h v q).1 e
    omega
  · rintro i (e|e)
    · obtain ⟨j,v,w⟩ := a.full i e
      exact ⟨j,v.trans_le (Nat.le_add_right _ t.1),(cat_left v).trans w⟩
    obtain ⟨j,v,w⟩ := b.full i e
    exact ⟨_,Nat.add_lt_add_left v l.1,(cat_right v).trans w⟩

end

/-! P.6. Classify the axes with scalar operations. Store nonpivot heavy rows and columns at the end and keep all ordinary column pairs out of the selector array. -/
section
variable {F : Type} [Field F]

abbrev Info := ℕ × Bool × Bool
abbrev Header := (ℕ × ℕ) × Mem Info
abbrev Board := Header × Mem Ids

def readOwner (x : Header) (i : ℕ) :=
  if (x.2 i).2.2 then (x.2 i).1 else x.1.1

def board (x : Header) : Board := (x,preimages (readOwner x) x.1.1)

namespace Board
variable (x : Board)
def n := x.1.1.1
def key := x.1.1.2
def owner (j : ℕ) := (x.1.2 j).1
def live (j : ℕ) := (x.1.2 j).2.1
def row (j : ℕ) := (x.1.2 j).2.2
def isHead (j : ℕ) := decide (x.owner j = j)
def busy (j : ℕ) := decide (0 < (x.2 (x.owner j)).1)
def actual (j : ℕ) := x.live j && x.busy j
def leader (j : ℕ) := x.actual j && x.isHead j
def simple (j : ℕ) := x.live j && !x.busy j && !x.isHead j
def late (j : ℕ) := decide (x.owner j = x.key) && !x.isHead j
def pick (h b : Bool) (j : ℕ) :=
  x.actual j && decide (x.late j = h) && decide (x.row j = b)

def hubs := enumerate x.leader x.n
def pure := enumerate x.simple x.n
def slice (h b : Bool) := enumerate (x.pick h b) x.n
def strip (h : Bool) := cat (x.slice h true) (x.slice h false)
def withRows := cat (x.strip false) (x.slice true true)
def shared := cat x.withRows (x.slice true false)

end Board

namespace Board
variable (x : Board)
theorem listed_slice (h b : Bool) :
    Listed (x.slice h b) (fun i : Fin x.n => x.actual i.val = true ∧
      x.late i.val = h ∧ x.row i.val = b) :=
  listed _ fun _ => by simp [pick,and_assoc]

theorem listed_strip (h : Bool) :
    Listed (x.strip h) (fun i : Fin x.n => x.actual i.val = true ∧ x.late i.val = h) := by
  apply ((x.listed_slice h true).cat (x.listed_slice h false)
    (fun _ a b => Bool.false_ne_true (b.2.2.symm.trans a.2.2))).replace
  intro i; cases x.row i.val <;> simp

theorem listed_withRows : Listed x.withRows (fun i : Fin x.n =>
    x.actual i.val = true ∧ (x.late i.val = false ∨ x.row i.val = true)) := by
  apply ((x.listed_strip false).cat (x.listed_slice true true)
    (fun _ a b => Bool.false_ne_true (a.2.symm.trans b.2.1))).replace
  intro i; cases x.late i.val <;> simp

theorem listed_shared : Listed x.shared (fun i : Fin x.n => x.actual i.val = true) := by
  apply (x.listed_withRows.cat (x.listed_slice true false) ?_).replace
  · intro i; cases x.late i.val <;> cases x.row i.val <;> simp
  · intro i a b
    rcases a.2 with t|t
    · exact Bool.false_ne_true (t.symm.trans b.2.1)
    · exact Bool.false_ne_true (b.2.2.symm.trans t)

theorem listed_hubs : Listed x.hubs (fun i : Fin x.n => x.leader i.val = true) :=
  listed _ fun _ => Iff.rfl

theorem listed_pure : Listed x.pure (fun i : Fin x.n => x.simple i.val = true) :=
  listed _ fun _ => Iff.rfl
end Board

end

/-! Costs of constructing the row counters, ordered coordinate lists and inverse addresses by single-cell accesses. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {X : Type} {l t : X → Ids} {p : X → Board} {i : X → ℕ}

theorem pay_cat {a : I → X} {v w : I → Ids} (u : Paid F a v T) (g : Paid F a w T)
    (b : Budget T) (h : ∀ i, (((v i).1+(w i).1:ℕ):ℝ) ≤ T i) :
    Paid F a (fun i => cat (v i) (w i)) T := by
  have z := Fixed.var (F:=F) (X:=Ids × Ids)
  have y := Fixed.var (F:=F) (X:=(Ids × Ids) × ℕ)
  have r := y.fst.fst
  have f := (y.snd.lt r.fst).by_test (r.snd.get y.snd)
    (y.fst.snd.snd.get (y.snd.dec r.fst))
  have n := z.fst.fst.inc z.snd.fst
  exact (u.pair g).seq ((n.paid _ b).pair (n.payTab (.num 0) f _ b h))

theorem pay_back {a : I → X} {v : I → Ids} (u : Paid F a v T)
    (b : Budget T) (h : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F a (fun i => back (v i)) T := by
  have z := Fixed.var (F:=F) (X:=Ids × ℕ)
  exact u.seq (Refine.paid_last Fixed.left (z.fst.snd.get z.snd) _ b h)

theorem pay_board (a : I → Header)
    (b : Budget T) (h : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (fun i => board (a i)) T := by
  have x := Fixed.var (F:=F) (X:=Header)
  have v := Fixed.var (F:=F) (X:=Header × ℕ)
  have y := v.fst.snd.get v.snd
  exact Paid.input.pair (x.fst.fst.preimages (y.snd.snd.branch y.fst v.fst.fst.fst) _ b h)

theorem fixed_busy (v : Fixed F p) (k : Fixed F i) :
    Fixed F (fun x => (p x).busy (i x)) :=
  (Fixed.num 0).lt (v.snd.get (v.fst.snd.get k).fst).fst

theorem fixed_at (v : Fixed F p) (k : Fixed F i) :
    Fixed F (fun x => (p x).isHead (i x)) :=
  (v.fst.snd.get k).fst.eq k

theorem fixed_actual (v : Fixed F p) (k : Fixed F i) :
    Fixed F (fun x => (p x).actual (i x)) :=
  (v.fst.snd.get k).snd.fst.both (fixed_busy v k)

theorem fixed_eq {a : X → Bool} (v : Fixed F a) (b : Bool) :
    Fixed F (fun x => decide (a x = b)) :=
  (v.xor (.bit b)).neg.congr (fun x => by cases a x <;> cases b <;> rfl)

/-! The sum of the two strips has at most one record per axis. Both the row and column suffixes of the heavy component cost linear time. -/
section
variable (a : I → Board) (b : Budget T) (m : ∀ i, ((a i).n:ℝ) ≤ T i)

include b m
theorem pay_hubs : Paid F a (fun i => (a i).hubs) T := by
  have z := Fixed.var (F:=F) (X:=Board)
  have v := Fixed.var (F:=F) (X:=Board × ℕ)
  exact z.fst.fst.fst.enumerate
    ((fixed_actual v.fst v.snd).both (fixed_at v.fst v.snd)) _ b m

theorem pay_pure : Paid F a (fun i => (a i).pure) T := by
  have z := Fixed.var (F:=F) (X:=Board)
  have v := Fixed.var (F:=F) (X:=Board × ℕ)
  have u := (v.fst.fst.snd.get v.snd).snd.fst.both (fixed_busy v.fst v.snd).neg
  exact z.fst.fst.fst.enumerate (u.both (fixed_at v.fst v.snd).neg) _ b m

theorem pay_slice (h c : Bool) : Paid F a (fun i => (a i).slice h c) T := by
  have z := Fixed.var (F:=F) (X:=Board)
  have v := Fixed.var (F:=F) (X:=Board × ℕ)
  have u := v.fst.fst.snd.get v.snd
  have l := (u.fst.eq v.fst.fst.fst.snd).both (fixed_at v.fst v.snd).neg
  have k := ((fixed_actual v.fst v.snd).both (fixed_eq l h)).both (fixed_eq u.snd.snd c)
  exact z.fst.fst.fst.enumerate k _ b m

theorem pay_strip (h : Bool) : Paid F a (fun i => (a i).strip h) T :=
  pay_cat (pay_slice a b m h true) (pay_slice a b m h false) b fun i =>
    (Nat.cast_le.mpr ((a i).listed_strip h).le).trans (m i)

theorem pay_withRows : Paid F a (fun i => (a i).withRows) T :=
  pay_cat (pay_strip a b m false) (pay_slice a b m true true) b fun i =>
    (Nat.cast_le.mpr (a i).listed_withRows.le).trans (m i)

theorem pay_shared : Paid F a (fun i => (a i).shared) T :=
  pay_cat (pay_withRows a b m) (pay_slice a b m true false) b fun i =>
    (Nat.cast_le.mpr (a i).listed_shared.le).trans (m i)

end

end

end NR53.Packing
