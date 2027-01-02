import NR53.StackRunVisible

/-! Locate any prefix of the tape and read the exact scalar state before its next push. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Refill.Fast
open Finset Front Phys Postorder.Split Contacts.Remap
variable {F : Type} [Field F] [DecidableEq F] {i j k a b m n o t h r : ℕ}
  {x : File F} {d : Table} {ι : Type*} {T : ι → ℝ}

section

def past (d : Table) (o k : ℕ) :=
  if decide (k < d.1) then decide (o < cut d (k+1)) else true

def zone (d : Table) (o : ℕ) := Bisect.boundary (past d o) d.1
def partialAt (q : Cache F) (i o k : ℕ) :=
  if k < q.1.1.2.1.1 then block q.1.1.1 q.1.1.2 q.1.2 k i o (q.2 k i)
  else q.2 k i

def prefixAt (q : Cache F) (i o : ℕ) := partialAt q i o (zone q.1.1.2.1 o)

theorem zone_spec (d : Table) (o : ℕ) :
    let k := zone d o
    k ≤ d.1 ∧ (k < d.1 → o < cut d (k+1)) ∧ (0 < k → cut d k ≤ o) := by
  intro k
  obtain ⟨b,l,r⟩ := Bisect.spec (by simp [past] : past d o d.1 = true)
  change k ≤ d.1 at b
  refine ⟨b,?_,?_⟩
  · intro h
    have y : past d o k = true := l
    rw [past,ite_eq_left (decide_eq_true h)] at y
    exact of_decide_eq_true y
  intro h
  have y : past d o (k-1) = false := r h
  rw [past,ite_eq_left (decide_eq_true (by omega : k-1 < d.1)),Nat.sub_add_cancel h] at y
  exact Nat.le_of_not_gt (of_decide_eq_false y)

variable {v : Ranges}
namespace Good
variable (g : Good x v)
include g

theorem zone_low (o : ℕ) : cut v.1 (zone v.1 o) ≤ o := by
  rcases (zone v.1 o).eq_zero_or_pos with e|e
  · rw [e,g.partition.zero];exact Nat.zero_le _
  exact (zone_spec _ _).2.2 e

theorem zone_valid (h : o < x.count) :
    zone v.1 o < v.1.1 ∧ cut v.1 (zone v.1 o) ≤ o ∧ o < cut v.1 (zone v.1 o+1) := by
  obtain ⟨b,u,_⟩ := zone_spec v.1 o
  have l := g.zone_low o
  have e := b.lt_of_ne (by intro p;rw [p,g.partition.last] at l; exact h.not_ge l)
  exact ⟨e,l,u e⟩

theorem prefix_value (e : i < x.width) (h : o ≤ x.count) :
    prefixAt (cache x v) i o = state x i o := by
  let k := zone v.1 o
  have b : k ≤ v.1.1 := (zone_spec v.1 o).1
  have l := g.zone_low o
  change (if k < v.1.1 then block x v (totals x) k i o (sample x v k i) else sample x v k i) = _
  rw [g.sample_at e b]
  by_cases t : k < v.1.1
  · rw [ite_eq_left t];exact (g.state_at t l ((zone_spec v.1 o).2.1 t).le e).symm
  · rw [ite_eq_right t]
    have d : cut v.1 k = x.count := congrArg (cut v.1) (b.eq_of_not_lt t) |>.trans g.partition.last
    exact congrArg (state x i) (l.antisymm (h.trans_eq d.symm))

end Good

end

/-! A predecessor query returns the actual record that installed the current slot. -/
section

def ordinal (q : Cache F) (i j k : ℕ) :=
  q.1.1.2.2.1 k i + (j-(q.2 k i).2.1.1)
def birth (q : Cache F) (i j : ℕ) :=
  ordinal q i j (locate q.2 q.1.1.2.1.1 i j)
def height (q : Cache F) (i o : ℕ) := (prefixAt q i o).2.1.1
def recent (q : Cache F) (i o : ℕ) := birth q i (height q i o-1)

def touches (x : File F) (o i : ℕ) := (x.flags o).2.2.2.2 i
def headAt (x : File F) (o i : ℕ) := (x.cell i o).1

theorem head_add (y : touches x o i = true) :
    headAt x (o+1) i = peak x o := by
  exact congrArg (fun v : Info F => v.1.1) (state_add y)

theorem same_depth (e : a ≤ b) (p : depth x i b = depth x i a) :
    state x i b = state x i a := by
  induction b,e using Nat.le_induction with
  | base => rfl
  | succ b l ih =>
    have t := depth_mono x i l
    by_cases y : touches x b i = true
    · rw [depth_add y] at p;omega
    rw [state_skip y,ih ((depth_skip y).symm.trans p)]

theorem head_same (e : a ≤ b) (p : depth x i b = depth x i a) :
    headAt x b i = headAt x a i := congrArg (fun v : Info F => v.1.1) (same_depth e p)

variable {v : Ranges}
namespace Good
variable (g : Good x v)
include g

theorem born (e : i < x.width) (q : j < depth x i x.count) :
    let o := birth (cache x v) i j
    o < x.count ∧ touches x o i = true ∧ depth x i o = j := by
  let k := locate (sample x v) v.1.1 i j
  obtain ⟨b,l,u⟩ := g.owner e q
  change k < v.1.1 at b
  change depth x i (cut v.1 k) ≤ j at l
  change j < depth x i (cut v.1 (k+1)) at u
  rw [g.height_at b (g.partition.step _ b).le le_rfl e] at u
  let t := v.2.1 k i + (j-depth x i (cut v.1 k))
  have r : v.2.1 k i ≤ t := Nat.le_add_right _ _
  have h : cut v.1 k ≤ t := (g.inside k b i e).1.trans r
  have p : t < cut v.1 (k+1) := by unfold t;omega
  have a : depth x i t = j := by
    rw [g.height_at b h p.le e];unfold t;omega
  have w : birth (cache x v) i j = t := by
    change v.2.1 k i + (j-(sample x v k i).2.1.1) = _
    rw [g.sample_at e b.le];rfl
  rw [w]
  exact ⟨p.trans_le (g.partition.upper b),(g.live k b t h p i e).2 r,a⟩

theorem height_eq (e : i < x.width) (l : o ≤ x.count) :
    height (cache x v) i o = depth x i o := by
  rw [height,g.prefix_value e l];rfl

theorem most_recent (e : i < x.width) (l : o ≤ x.count) (p : 0 < depth x i o) :
    let a := recent (cache x v) i o
    a < o ∧ touches x a i = true ∧ depth x i (a+1) = depth x i o ∧ headAt x o i = peak x a := by
  rw [recent,g.height_eq e l]
  let t := birth (cache x v) i (depth x i o-1)
  obtain ⟨_,z,h⟩ := g.born e ((show depth x i o-1 < depth x i o by omega).trans_le (depth_mono x i l))
  change touches x t i = true at z
  change depth x i t = depth x i o-1 at h
  have u : t < o := by
    by_contra! r
    have := depth_mono x i r
    omega
  have w : depth x i (t+1) = depth x i o := by rw [depth_add z,h,Nat.sub_add_cancel p]
  exact ⟨u,z,w,(head_same u w.symm).trans (head_add z)⟩

end Good

end

/-! The prefix and preceding-record lookups take logarithmic time even on long runs. -/
theorem paid_birth (a : ι → Ask F) :
    Paid F a (fun i => birth (a i).1.1 (a i).1.2 (a i).2) (fun i => price (a i).1.1) := by
  have y := Fixed.var (F:=F) (X:=Ask F × ℕ)
  have t := y.fst.fst.fst
  have r := (y.snd.lt t.fst.fst.snd.fst.fst).branch
    (y.fst.snd.lt ((t.snd.get (y.snd.inc (.num 1))).get y.fst.fst.snd).snd.fst.fst) (.bit true)
  have z := Fixed.var (F:=F) (X:=Ask F)
  have k := Bisect.paid (a:=a) (f:=fun i => test (a i).1.1.2
      (a i).1.1.1.1.2.1.1 (a i).1.2 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) z.fst.fst.fst.fst.snd.fst.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  have a₀ : Fixed F (fun s : Ask F × ℕ => ordinal s.1.1.1 s.1.1.2 s.1.2 s.2) :=
    ((t.fst.fst.snd.snd.fst.get y.snd).get y.fst.fst.snd).inc
      (y.fst.snd.dec ((t.snd.get y.snd).get y.fst.fst.snd).snd.fst.fst)
  exact (Paid.input.pair k).thenFixed a₀ (fun _ => price_pos _)

theorem paid_prefix (a : ι → Ask F) :
    Paid F a (fun i => prefixAt (a i).1.1 (a i).1.2 (a i).2) (fun i => price (a i).1.1) := by
  have y := Fixed.var (F:=F) (X:=Ask F × ℕ)
  have t := y.fst.fst.fst
  have r := (y.snd.lt t.fst.fst.snd.fst.fst).branch
    (y.fst.snd.lt (t.fst.fst.snd.fst.snd.get (y.snd.inc (.num 1))).snd) (.bit true)
  have z := Fixed.var (F:=F) (X:=Ask F)
  have k := Bisect.paid (a:=a) (f:=fun i => past (a i).1.1.1.1.2.1 (a i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) z.fst.fst.fst.fst.snd.fst.fst
    (r.paid (fun j : ι × ℕ => (a j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  have a₀ : Fixed F (fun s : Ask F × ℕ => partialAt s.1.1.1 s.1.1.2 s.1.2 s.2) := by
    have q := (t.snd.get y.snd).get y.fst.fst.snd
    exact (y.snd.lt t.fst.fst.snd.fst.fst).by_test
      (fixed_block t.fst.fst.fst t.fst.fst.snd t.fst.snd y.snd y.fst.fst.snd y.fst.snd q) q
  exact (Paid.input.pair k).thenFixed a₀ (fun _ => price_pos _)

theorem paid_recent (a : ι → Ask F) :
    Paid F a (fun i => recent (a i).1.1 (a i).1.2 (a i).2) (fun i => price (a i).1.1) := by
  have q := (paid_prefix a).snd.fst.fst
  have y := Fixed.var (F:=F) (X:=ℕ)
  have e := q.thenFixed (y.dec (.num 1)) (fun i => price_pos _)
  exact (Paid.input.fst.pair e).seq (paid_birth _)

end NR53.Branched.Refill.Fast
