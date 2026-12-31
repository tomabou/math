import NR53.PendingSides
import NR53.PendingAccess

/-! Separate the obligations of the event sequence from the online data structure invariant. In particular, nesting, congestion, and dimension bounds refer to stored masks, not a proposed offline reordering. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Windows.Pending
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j l s w c : ℕ} {δ : ℝ} {u v : Mem Bool} {x y : Mem F}

section
variable {z : Board F} {o b : Bool} {r t : ℕ} {a : F}

def slot (z : Board F) (b o : Bool) :=
  if o then (pick z b).1 else (pick z b).2

def packet (n p s : ℕ) (z : Board F) (b o : Bool) : Batch F :=
  view (span n p b) (span p n b) s (slot z b o)

structure Room (n p s : ℕ) : Prop where
  pos : 0 < s
  rows : s*s ≤ n
  cols : s*s ≤ p

structure Shape (n p s c : ℕ) (z : Board F) : Prop where
  light : Short n p (c*s) z
  family : Forest n p z
  width : ∀ b o, (slot z b o).1 ≤ span p n b

structure Ready (n p s c : ℕ) (z : Board F) : Prop extends Room n p s, Shape n p s c z where
  good : Valid n p z

theorem Valid.part (h : Valid n p z) (b o : Bool) :
    Indexed (span n p b) (slot z b o) := by
  cases b <;> cases o
  · exact h.2.2
  · exact h.2.1
  · exact h.1.2
  · exact h.1.1

theorem Shape.part (h : Shape n p s c z) (b o : Bool) :
    Sparse (span n p b) (slot z b o).1 (c*s) (slot z b o).2.1 ∧
    NestedRows (span n p b) (slot z b o).1 (slot z b o).2.1 := by
  cases b <;> cases o
  · exact ⟨h.light.2.2,h.family.2.2⟩
  · exact ⟨h.light.2.1,h.family.2.1⟩
  · exact ⟨h.light.1.2,h.family.1.2⟩
  · exact ⟨h.light.1.1,h.family.1.1⟩

theorem Ready.fit (h : Ready n p s c z) (b o : Bool) :
    Fit (packet n p s z b o) c := by
  refine ⟨⟨h.pos,?_,?_,h.width b o⟩,⟨(h.good.part b o).support,(h.part b o).2⟩,
    (h.part b o).1⟩
  · cases b;exact h.cols;exact h.rows
  · cases b;exact h.rows;exact h.cols

theorem slot_mass (z : Board F) (b o : Bool) :
    (slot z b o).1 ≤ mass z := by
  cases b <;> cases o <;> simp [mass,slot,pick,weight] <;> omega

/-! Closing a time interval. Add the four blocked products to the base table, with transposed indexing on the second side. All lists can then be discarded. -/
abbrev Quad (F : Type) := (Grid F × Grid F) × Grid F × Grid F

def products (n p s : ℕ) (z : Board F) : Quad F :=
  ((run (packet n p s z true true),run (packet n p s z true false)),
   run (packet n p s z false true),run (packet n p s z false false))

def combine (n p : ℕ) (B : Grid F) (q : Quad F) :=
  rectangle n p (fun i j =>
    B i j + ((q.1.1 i j + q.1.2 i j) + (q.2.1 j i + q.2.2 j i)))

def finish (n p s : ℕ) (z : Board F) := combine n p z.1 (products n p s z)

def flush (n p s : ℕ) (z : Board F) := start (finish n p s z)

theorem Ready.cell (h : Ready n p s c z) (b o : Bool) (e : i < span n p b)
    (g : j < span p n b) :
    run (packet n p s z b o) i j = query (slot z b o) i j :=
  (h.good.part b o).close_value (h.fit b o) e g

theorem Ready.finish_eq (h : Ready n p s c z) (e : i < n) (g : j < p) :
    finish n p s z i j = read z i j := by
  dsimp only [finish,combine,products]
  rw [rectangle_in _ e g,h.cell true true e g,h.cell true false e g,
    h.cell false true g e,h.cell false false g e]
  rfl

theorem Ready.read_flush (h : Ready n p s c z) (e : i < n) (g : j < p) :
    read (flush n p s z) i j = read z i j := by rw [flush,read_start,h.finish_eq e g]

theorem Shape.initial (B : Grid F) : Shape n p s c (start B) := by
  constructor
  · simp [Short,start,Light,clean,blank,Sparse,group]
  · simp [Forest,start,Families,clean,blank,NestedRows]
  · intro b o;cases b <;> cases o <;> exact Nat.zero_le _

theorem Room.initial (h : Room n p s) (B : Grid F) : Ready n p s c (start B) :=
  ⟨h,Shape.initial B,start_ok⟩

/-! A common scalar budget for every orientation, proportional to the area plus the actual number of pending additions times the longer dimension and the step size. -/
def volume (n p s c k : ℕ) := (c+2)*n*p+2*(n+p)*k*s
def scale (δ : ℝ) (s : ℕ) := ((s*s:ℕ):ℝ)^δ
def expense (δ : ℝ) (n p s c k : ℕ) := scale δ s * (volume n p s c k:ℝ)

theorem bound_span (n p : ℕ) (b : Bool) : span n p b ≤ n+p := by
  cases b
  · exact Nat.le_add_left _ _
  · exact Nat.le_add_right _ _

theorem packet_volume (n p s c : ℕ) (z : Board F) (b o : Bool) :
    span p n b * allowance (packet n p s z b o) c ≤ volume n p s c (mass z) := by
  change span p n b * ((c+2)*span n p b + 2*(slot z b o).1*s) ≤ _
  rw [mul_add,volume]
  apply Nat.add_le_add
  · cases b <;> simp [span,axis] <;> exact le_of_eq (by ring)
  · rw [show span p n b * (2*(slot z b o).1*s) = 2*span p n b*(slot z b o).1*s by ring]
    have h := bound_span p n b
    rw [add_comm] at h
    gcongr
    exact slot_mass z b o

theorem packet_cost (δ : ℝ) (n p s c : ℕ) (z : Board F) (b o : Bool) :
    time δ (packet n p s z b o) c ≤ expense δ n p s c (mass z) := by
  let d := packet n p s z b o
  change (span p n b:ℝ) * scale δ s * (allowance d c:ℝ) ≤ _
  rw [mul_comm _ (scale δ s),mul_assoc,expense]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scale;positivity)
  exact_mod_cast packet_volume n p s c z b o

theorem Ready.budget (h : Ready n p s c z) (q : 0 ≤ δ) :
    1 ≤ expense δ n p s c (mass z) :=
  ((h.fit true true).one q c).trans (packet_cost ..)

theorem Ready.rectangle (h : Ready n p s c z) (q : 0 ≤ δ) :
    (n:ℝ) ≤ expense δ n p s c (mass z) ∧ (p:ℝ) ≤ expense δ n p s c (mass z) ∧
      (n:ℝ)*p ≤ expense δ n p s c (mass z) := by
  obtain ⟨a,b,r⟩ := (h.fit true true).rect q c
  have d := packet_cost δ n p s c z true true
  exact ⟨a.trans d,b.trans d,r.trans d⟩

end

/-! No charge for the laminarity certificate itself. Only the dimensions, step size and current board are supplied to this executable. In particular, it is uniform over all congestion bounds. -/
section
variable {a : I → X} {n₁ p₁ s₁ : X → ℕ} {z : X → Board F} {c₁ : I → ℕ}

theorem fixed_packet (f : Fixed F n₁) (g : Fixed F p₁) (r : Fixed F s₁)
    (v : Fixed F z) (b o : Bool) :
    Fixed F (fun i => packet (n₁ i) (p₁ i) (s₁ i) (z i) b o) := by
  have w := (Fixed.bit b).branch v.snd.fst v.snd.snd
  exact fixed_view ((Fixed.bit b).branch f g) ((Fixed.bit b).branch g f)
    r ((Fixed.bit o).branch w.fst w.snd)

theorem finish_paid (q : 0 < δ) (f : Fixed F n₁) (g : Fixed F p₁) (r : Fixed F s₁)
    (v : Fixed F z) (e : ∀ i, Ready (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (c₁ i) (z (a i))) :
    Paid F a (fun i => finish (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (z (a i)))
      (fun i => expense δ (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (c₁ i) (mass (z (a i)))) := by
  let U := fun i => expense δ (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (c₁ i) (mass (z (a i)))
  have h : Budget U := fun i => (e i).budget q.le
  have part (b o : Bool) : Paid F a (fun i =>
      run (packet (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (z (a i)) b o)) U := by
    apply ((fixed_packet f g r v b o).paid a h).seq
    exact (paid_run q _ c₁ (fun i => (e i).fit b o)).mono (fun i => packet_cost ..)
  have w := ((part true true).pair (part true false)).pair
    ((part false true).pair (part false false))
  have t := Fixed.var (F:=F) (X:=X × Quad F)
  have d := Fixed.var (F:=F) (X:=((X × Quad F) × ℕ) × ℕ)
  have B := d.fst.fst.fst.seq v.fst
  have Q := d.fst.fst.snd
  have i := d.fst.snd
  have j := d.snd
  have x := ((Q.fst.fst.get i).get j).add ((Q.fst.snd.get i).get j)
  have y := ((Q.snd.fst.get j).get i).add ((Q.snd.snd.get j).get i)
  have m := ((B.get i).get j).add (x.add y)
  exact (Paid.input.pair w).seq ((t.fst.seq f).payRect (t.fst.seq g) m _
    h (fun i => (e i).rectangle q.le))

theorem flush_paid (q : 0 < δ) (f : Fixed F n₁) (g : Fixed F p₁) (r : Fixed F s₁)
    (v : Fixed F z) (e : ∀ i, Ready (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (c₁ i) (z (a i))) :
    Paid F a (fun i => flush (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (z (a i)))
      (fun i => expense δ (n₁ (a i)) (p₁ (a i)) (s₁ (a i)) (c₁ i) (mass (z (a i)))) :=
  (finish_paid q f g r v e).thenFixed (fixed_start Fixed.var)
    (fun i => (e i).budget q.le)

end

/-! The request consists of a time, a bulk bit, a side bit, a mode bit, two addresses, and a scalar or a mask and vector. A scalar operation returns the old cell and can optionally replace it. A bulk operation adds one multiple of the current pivot to each marked axis. -/
section

abbrev Action (F : Type) := ((ℕ × Bool) × Bool × Bool) × (ℕ × ℕ) × F × Mem Bool × Mem F

def clock (a : Action F) := a.1.1.1
def bulk (a : Action F) := a.1.1.2
def side (a : Action F) := a.1.2.1
def mode (a : Action F) := a.1.2.2
def fst (a : Action F) := a.2.1.1
def snd (a : Action F) := a.2.1.2
def arg (a : Action F) := a.2.2.1
def mask (a : Action F) := a.2.2.2.1
def vector (a : Action F) := a.2.2.2.2

def Legal (n p : ℕ) (a : Action F) : Prop :=
  if bulk a then fst a < span n p (side a) else fst a < n ∧ snd a < p

def execute (n p : ℕ) (z : Board F) (a : Action F) : F × Board F :=
  if bulk a then
    (0,push n p z (side a) (mode a) (fst a) (mask a) (vector a))
  else
    (read z (fst a) (snd a),
      if mode a then assign z (fst a) (snd a) (arg a) else z)

def Represents (n p : ℕ) (z : Board F) (B : Grid F) :=
  ∀ i < n, ∀ j < p, read z i j = B i j

def unit (a : Action F) : ℕ := if bulk a then 1 else 0

variable {z : Board F} {a : Action F} {B : Grid F}

theorem mass_step : mass (execute n p z a).2 = mass z + unit a := by
  unfold execute unit
  split
  · exact mass_push
  · simp only [Nat.add_zero];split <;> rfl

theorem Represents.flush_step (h : Represents n p z B) (q : Ready n p s c z) :
    Represents n p (flush n p s z) B :=
  fun _ e _ g => (q.read_flush e g).trans (h _ e _ g)

end

end NR53.Windows.Pending
