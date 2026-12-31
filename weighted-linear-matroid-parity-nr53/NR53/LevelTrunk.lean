import NR53.LevelCells
import NR53.BisectCost
import NR53.BandsRows
import NR53.RestitchWide

/-! The first unequal depth, with a sentinel after the last frame, is located by logarithmically many scalar tests. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands.Level
open Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Packing
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {h h' : Fin n → Pile F} {i j : Fin n}
  {L : Set (Fin n)}
  {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {o : H → Prop}
variable {K T V : Set (Fin n)} {k a c : Fin n}
variable [DecidableEq F] {x : Cabinet F} {d e : ℕ}

section
variable {I : Type*} {X : Type} {z : X → Cabinet F} {r s t : X → ℕ}

def apart (x : Cabinet F) (i j d : ℕ) :=
  decide (depth x i < d) || decide (depth x j < d) ||
    !(decide (label x i d = label x j d))

def boundary (x : Cabinet F) (i j : ℕ) :=
  Bisect.boundary (apart x i j) (depth x i+1)

theorem fixed_depth (a : Fixed F z) (b : Fixed F r) :
    Fixed F (fun x => depth (z x) (r x)) := (a.snd.get b).snd.fst

theorem fixed_label (a : Fixed F z) (b : Fixed F r) (c : Fixed F s) :
    Fixed F (fun x => label (z x) (r x) (s x)) := by
  have l := a.snd.get b
  exact Fixed.by_test (c.eq (.num 0)) (a.fst.fst.fst.fst.snd.fst.get b)
    (l.snd.snd.get (l.snd.fst.dec c)).snd.fst

theorem fixed_apart (a : Fixed F z) (b : Fixed F r) (c : Fixed F s) (e : Fixed F t) :
    Fixed F (fun x => apart (z x) (r x) (s x) (t x)) :=
  (((fixed_depth a b).lt e).either ((fixed_depth a c).lt e)).either
    (((fixed_label a b e).eq (fixed_label a c e)).neg)

theorem paid_boundary (z : I → Cabinet F) (r s : I → ℕ) :
    Paid F (fun i => (z i,r i,s i)) (fun i => boundary (z i) (r i) (s i))
      (fun i => (logFactor (depth (z i) (r i)+1):ℝ)) := by
  let S := Cabinet F × ℕ × ℕ
  let y := fun i => (z i,r i,s i)
  have v := Fixed.var (F:=F) (X:=S)
  have u := Fixed.var (F:=F) (X:=S × ℕ)
  have h : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  have t := fixed_apart u.fst.fst u.fst.snd.fst u.fst.snd.snd u.snd
  have w := Bisect.paid (a:=y) (f:=fun i => apart (z i) (r i) (s i)) h
    ((fixed_depth v.fst v.snd.fst).inc (.num 1)) (t.paid _ (h.pull Prod.fst))
  exact w.mono (fun _ => (mul_one _).le)

end

/-! A earlier of common labels ends exactly at the computed boundary. Both directions cover zero and full-height prefixes. -/
section
variable (w : Own x n) (t : Ordered n x)

include w t

def common (x : Cabinet F) (i j : Fin n) (d : ℕ) :=
  ∃ k, i ∈ cell x d k ∧ j ∈ cell x d k

theorem together : apart x i.val j.val d = false ↔ common x i j d := by
  simp only [apart,Bool.or_eq_false_iff,decide_eq_false_iff_not,not_lt,
    Bool.not_eq_false',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨_,(layers w t d).valid i a⟩,⟨a,rfl⟩,b,c.symm⟩
  · rintro ⟨k,⟨a,r⟩,b,s⟩
    exact ⟨⟨a,b⟩,r.trans s.symm⟩

theorem back (h : common x i j (d+1)) : common x i j d := by
  obtain ⟨k,p,q⟩ := h
  obtain ⟨a,g⟩ := (layers w t d).covers i (Nat.le_of_succ_le p.1)
  have u := (layers w t d).part g p
  rw [u] at q
  exact ⟨a,g,q.1⟩

theorem earlier (l : d ≤ e) (h : common x i j e) : common x i j d := by
  induction l with
  | refl => exact h
  | step _ ih => exact ih (back w t h)

theorem common_iff : common x i j d ↔ d < boundary x i.val j.val := by
  have a := Bisect.spec (n:=depth x i.val+1) (f:=apart x i.val j.val)
    (by simp [apart])
  change _ ∧ apart x i.val j.val (boundary x i.val j.val) = true ∧
    (0 < boundary x i.val j.val → apart x i.val j.val (boundary x i.val j.val-1) = false) at a
  constructor
  · intro h
    by_contra! v
    exact Bool.false_ne_true (((together w t).mpr (earlier w t v h)).symm.trans a.2.1)
  · intro l
    exact earlier w t (Nat.le_sub_one_of_lt l)
      ((together w t).mp (a.2.2 (Nat.zero_lt_of_lt l)))

theorem cell_iff (v : i ∈ cell x d k) :
    j ∈ cell x d k ↔ d < boundary x i.val j.val := by
  rw [← common_iff w t]
  refine ⟨fun p => ⟨k,v,p⟩,?_⟩
  rintro ⟨a,p,q⟩
  rw [separate v p]
  exact q

theorem lower_set (u : i ∈ cell x d j) (v : i ∈ cell x e k) (m : d ≤ e) :
    cell x e k ⊆ cell x d j :=
  fun _ r => (cell_iff w t u).mpr (m.trans_lt ((cell_iff w t v).mp r))

theorem contains (u : i ∈ cell x d k) :
    ∃ a, Seen (piles n x) (region n x a) (currentPin n x a) (cell x d k) k := by
  obtain ⟨a,b⟩ := (layers w t d).reach k ⟨_,u⟩
  exact ⟨a,b _ _ .self⟩

end

/-! A cell is identified by the row set and its root label. The test for a nonbinary cell walks just one axis list. -/
section

def width (x : Cabinet F) := x.1.1.1.1.1.1
def count (x : Cabinet F) := x.1.1.1.1.1.2
def head (x : Cabinet F) (i : Fin n) (d : ℕ) : Fin n :=
  if p : label x i.val d < n then ⟨_,p⟩ else i
def branch (x : Cabinet F) (i : Fin n) (d : ℕ) := {j | common x i j d}
def stamp (x : Cabinet F) (i : Fin n) (d : ℕ) :=
  (rows (row x n) (branch x i d),head x i d)
def members (x : Cabinet F) (i d : ℕ) :=
  NR53.enumerate (fun j => !(apart x i j d)) (width x)
def big (x : Cabinet F) (i d : ℕ) :=
  !(decide (depth x i < d)) && decide (2 < (members x i d).1)

structure Sound (n : ℕ) (x : Cabinet F) : Prop where
  dim : width x = n
  bound : count x ≤ n
  own : Own x n
  order : Ordered n x
  limit : upper n x

theorem sound [Fintype U] (r : InputOK R x.1.1.1.1) (b : Ordered n x) : Sound n x :=
  ⟨r.length,r.bound,own r,b,b.bounded r⟩

variable (p : Sound n x)
include p

theorem head_eq (h : d ≤ depth x i.val) :
    (head x i d).val = label x i.val d := by
  rw [head,dite_eq_left ((layers p.own p.order d).valid i h)]

theorem location (h : d ≤ depth x i.val) : i ∈ cell x d (head x i d) :=
  ⟨h,(head_eq p h).symm⟩

theorem area (h : d ≤ depth x i.val) : branch x i d = cell x d (head x i d) := by
  ext j
  exact (common_iff p.own p.order).trans (cell_iff p.own p.order (location p h)).symm

theorem held (h : d ≤ depth x i.val) : head x i d ∈ branch x i d := by
  rw [area p h]
  exact ((layers p.own p.order d).tree _ ⟨i,location p h⟩).here

theorem big_iff : big x i.val d = true ↔
    d ≤ depth x i.val ∧ IndexStack.wide (head x i d) (branch x i d) := by
  simp only [big,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt,decide_eq_true_eq]
  refine and_congr_right fun h => ?_
  unfold members
  rw [p.dim]
  exact Branched.Restitch.two_more (f:=id) (enumerate_spec _ _) Function.injective_id
    (fun k => by simp only [id,Bool.not_eq_true'];exact together p.own p.order) (fun k _ => ⟨k,rfl⟩) (held p h)

theorem big_depth (v : big x i.val d = true) : d ≤ depth x i.val :=
  ((big_iff p).mp v).1

theorem big_early (v : big x i.val e = true) (l : d ≤ e) : big x i.val d = true := by
  obtain ⟨h,b⟩ := (big_iff p).mp v
  exact (big_iff p).mpr ⟨l.trans h,lift_wide b (held p h)
    (fun _ r => earlier p.own p.order l r) _⟩

end

/-! One row set and a fixed pivot identify a contiguous run of wide parts, even on chains with repeated supports. -/
section
variable (p : Sound n x)

include p

theorem up (h : e ≤ depth x i.val) (u : d ≤ e)
    (r : Seen (past x e) (branch x i e) (head x i e) T k) :
    Seen (past x d) (branch x i d) (head x i d) T k := by
  induction u with
  | refl => exact r
  | @step j _ ih =>
    have w : j ≤ depth x i.val := Nat.le_of_succ_le h
    have a := location p w
    have b := location p h
    have z := layers p.own p.order j
    apply ih w
    rw [area p w]
    rw [area p h,past_lower,z.part a b] at r
    exact .child (z.coming a h).1 ⟨i,by rw [← z.part a b];exact b⟩ r

theorem link (v : big x i.val e = true) (u : d ≤ e)
    (l : (stamp x i e).1 = (stamp x i d).1) :
    linked (row x n) (head x i e) (head x i d) := by
  obtain ⟨h,b⟩ := (big_iff p).mp v
  have m := u.trans h
  have z : Tree (row x n) (past x d) (branch x i d) (head x i d) := by
    rw [area p m]
    exact (layers p.own p.order d).tree _ ⟨i,location p m⟩
  refine (up p h u (.self)).path z b ?_
  intro j a c
  have t : j ∈ (stamp x i d).1 := in_rows.mpr ⟨a,c⟩
  rw [← l] at t
  exact (in_rows.mp t).1

omit p in
theorem mid_link (u : linked γ k j) (v : linked γ a k) (e : j = a) :
    j = k := by
  subst j
  rcases u with r|⟨p,q⟩
  · exact r.symm
  rcases v with r|⟨b,_⟩
  · exact r
  simp [b] at q

theorem stable {b : ℕ} (a : d ≤ b) (m : b ≤ e) (v : big x i.val e = true)
    (q : stamp x i d = stamp x i e) : stamp x i d = stamp x i b := by
  have l : (stamp x i b).1 ⊆ (stamp x i d).1 :=
    rows_sub (fun _ r => earlier p.own p.order a r)
  have r : (stamp x i e).1 ⊆ (stamp x i b).1 :=
    rows_sub (fun _ r => earlier p.own p.order m r)
  have w : (stamp x i d).1 = (stamp x i b).1 := Subset.antisymm (by rw [q];exact r) l
  exact Prod.ext w (mid_link (link p (big_early p v m) a w.symm)
    (link p v m ((congrArg Prod.fst q).symm.trans w)) (congrArg Prod.snd q))

theorem limited :
    ∃ b : Finset (Finset (Fin n) × Fin n), b.card ≤ 4*count x+2 ∧
      ∀ (i : Fin n) (d : ℕ), big x i.val d = true → stamp x i d ∈ b := by
  obtain ⟨b,w,u⟩ := p.limit
  refine ⟨b,w,?_⟩
  intro i d g
  obtain ⟨l,v⟩ := (big_iff p).mp g
  have y := location p l
  obtain ⟨j,z⟩ := contains p.own p.order y
  rw [area p l] at v
  rw [stamp,area p l]
  exact u j _ _ z v

end

end NR53.Phys.Bands.Level
