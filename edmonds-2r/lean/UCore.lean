import Height

/-!
# Field-independent arithmetic pseudocode

A Job is a sequence of requests with continuations. The controller
manipulates addresses, finite indices and individual test results. The
controller never receives an element of the field. A gate appends one
scalar to the tape. Its continuation receives only the address. A
test passes one Boolean. A visit makes one loop transition (counter
update, limit check, dispatch and indexing).

The interpreter computes the value, tape, safety, number of steps and
peak height together. Only the chosen continuation runs.
-/
set_option autoImplicit false
namespace SymbolicRank.Uniform

inductive Slot where
  | zero
  | one
  | cell (i : ℕ)
  deriving Inhabited

instance : Zero Slot := ⟨.zero⟩
instance : One Slot := ⟨.one⟩

structure Tape (F : Type) where
  data : Array F

variable {F α β I J : Type}

namespace Tape
variable [Field F]

def valid (s : Tape F) : Slot → Prop
  | .cell i => i < s.data.size
  | _ => True

def read (s : Tape F) : Slot → F
  | .zero => 0
  | .one => 1
  | .cell i => s.data[i]?.getD 0

def next (s : Tape F) : Slot := .cell s.data.size

def push (s : Tape F) (x : F) : Tape F := ⟨s.data.push x⟩

instance : Preorder (Tape F) where
  le s t := ∀ a, s.valid a → t.valid a ∧ t.read a = s.read a
  le_refl _ := fun _ h => ⟨h,rfl⟩
  le_trans _ _ _ st tu := fun a h =>
    ⟨(tu _ (st a h).1).1, (tu _ (st a h).1).2.trans (st a h).2⟩

theorem le_push (s : Tape F) (x : F) : s ≤ s.push x := by
  rintro (_|_|i) h
  · exact ⟨trivial,rfl⟩
  · exact ⟨trivial,rfl⟩
  · change i < s.data.size at h
    constructor
    · simp only [push,valid,Array.size_push]
      omega
    · simp [push,read,Array.getElem?_push,h,h.ne]

variable [Height F]

structure Val (s : Tape F) (a : Slot) (x : F) (b : ℕ) : Prop where
  valid : s.valid a
  eq : s.read a = x
  bound : ht x ≤ b

def Vec (s : Tape F) (a : I → Slot) (x : I → F) (b : ℕ) :=
  ∀ i, s.Val (a i) (x i) b
def Mat (s : Tape F) (a : Matrix I J Slot) (x : Matrix I J F) (b : ℕ) :=
  ∀ i j, s.Val (a i j) (x i j) b

variable {s t : Tape F} {a : Slot} {x y : F} {b d : ℕ}

theorem zero (s : Tape F) : s.Val 0 0 1 := ⟨trivial,rfl,Height.zero⟩
theorem one (s : Tape F) : s.Val 1 1 1 := ⟨trivial,rfl,Height.one⟩
theorem last (s : Tape F) (x : F) {b : ℕ} (h : ht x ≤ b) :
    (s.push x).Val s.next x b := by
  exact ⟨by simp [push,valid,next],by simp [push,next,read],h⟩
theorem Val.use (v : s.Val a x b) (h : s ≤ t) : t.Val a x b :=
  ⟨(h _ v.valid).1,(h _ v.valid).2.trans v.eq,v.bound⟩
theorem Val.mono (v : s.Val a x b) (h : b ≤ d) : s.Val a x d :=
  ⟨v.valid,v.eq,v.bound.trans h⟩
theorem Val.congr (v : s.Val a x b) (h : x = y) : s.Val a y b := h ▸ v

variable {u : I → Slot} {v w : I → F} {m : Matrix I J Slot} {M N : Matrix I J F}
theorem Vec.use (p : s.Vec u v b) (h : s ≤ t) : t.Vec u v b :=
  fun i => (p i).use h
theorem Vec.mono (p : s.Vec u v b) (h : b ≤ d) : s.Vec u v d :=
  fun i => (p i).mono h
theorem Vec.congr (p : s.Vec u v b) (h : v = w) : s.Vec u w b := h ▸ p
theorem Mat.use (p : s.Mat m M b) (h : s ≤ t) : t.Mat m M b :=
  fun i j => (p i j).use h
theorem Mat.mono (p : s.Mat m M b) (h : b ≤ d) : s.Mat m M d :=
  fun i j => (p i j).mono h
theorem Mat.congr (p : s.Mat m M b) (h : M = N) : s.Mat m N b := h ▸ p
end Tape

inductive Job (α : Type) where
  | ret (a : α)
  | gate (op : Gate) (a b : Slot) (k : Slot → Job α)
  | test (a : Slot) (k : Bool → Job α)
  | advance (k : Unit → Job α)

namespace Job

def seqBind (p : Job α) (k : α → Job β) : Job β :=
  match p with
  | .ret a => k a
  | .gate op a b f => .gate op a b (fun x => seqBind (f x) k)
  | .test a f => .test a (fun x => seqBind (f x) k)
  | .advance f => .advance (fun u => seqBind (f u) k)

instance : Monad Job where
  pure := Job.ret
  bind := seqBind

def visit : Job Unit := .advance Job.ret
def add (a b : Slot) : Job Slot := .gate .add a b Job.ret
def sub (a b : Slot) : Job Slot := .gate .sub a b Job.ret
def mul (a b : Slot) : Job Slot := .gate .mul a b Job.ret
def div (a b : Slot) : Job Slot := .gate .div a b Job.ret
def neg (a : Slot) : Job Slot := sub 0 a
def inv (a : Slot) : Job Slot := div 1 a
def isZero (a : Slot) : Job Bool := .test a Job.ret
def nz (a : Slot) : Job Bool := .test a (fun b => .ret (!b))
end Job

structure Outcome (F α : Type) where
  tape : Tape F
  val : α
  cost : ℕ
  peak : ℕ
  safe : Prop

def Outcome.before (r : Outcome F α) (c h : ℕ) (ok : Prop) : Outcome F α :=
  ⟨r.tape,r.val,c+r.cost,max h r.peak,ok ∧ r.safe⟩

namespace Job
variable [Field F] [Height F] [DecidableEq F]

def run : Job α → Tape F → Outcome F α
  | .ret a, s => ⟨s,a,0,0,True⟩
  | .gate op a b k, s =>
    let x := s.read a
    let y := s.read b
    let z := op.eval x y
    ((k s.next).run (s.push z)).before 6 (ht z)
      (s.valid a ∧ s.valid b ∧ (op = .div → y ≠ 0))
  | .test a k, s => ((k (decide (s.read a = 0))).run s).before 4 0 (s.valid a)
  | .advance k, s => ((k ()).run s).before 4 0 True

theorem extends_tape (p : Job α) (s : Tape F) : s ≤ (p.run s).tape := by
  induction p generalizing s with
  | ret => exact le_rfl
  | gate _ _ _ _ ih =>
    rw [run]
    exact (s.le_push _).trans (ih _ _)
  | test _ _ ih => rw [run]; exact ih _ _
  | advance _ ih => rw [run]; exact ih () _

theorem run_bind (p : Job α) (q : α → Job β) (s : Tape F) :
    (p >>= q).run s =
      let r := p.run s
      ((q r.val).run r.tape).before r.cost r.peak r.safe := by
  change (seqBind p q).run s = _
  induction p generalizing s with
  | ret a => simp [seqBind,run,Outcome.before]
  | gate _ _ _ _ ih | test _ _ ih | advance _ ih =>
    simp only [seqBind,run,ih,Outcome.before,Nat.add_assoc,max_assoc,and_assoc]
end Job

variable [Field F] [Height F] [DecidableEq F]

structure Checks (s : Tape F) (p : Job α) (c H : ℕ) (P : Tape F → α → Prop) : Prop where
  safe : (p.run s).safe
  cost : (p.run s).cost ≤ c
  peak : (p.run s).peak ≤ H
  post : P (p.run s).tape (p.run s).val

namespace Checks
variable {s : Tape F} {p : Job α} {q : α → Job β}
   {c d e H G b b' : ℕ} {P Q : Tape F → α → Prop} {R : Tape F → β → Prop}

theorem done {a : α} (h : P s a) : Checks s (pure a) c H P :=
  ⟨trivial,Nat.zero_le _,Nat.zero_le _,h⟩

theorem mono (hp : Checks s p c H P) (hc : c ≤ d) (hh : H ≤ G) :
    Checks s p d G P := ⟨hp.safe,hp.cost.trans hc,hp.peak.trans hh,hp.post⟩

theorem map (hp : Checks s p c H P) (f : ∀ t, s ≤ t → ∀ a, P t a → Q t a) :
    Checks s p c H Q :=
  ⟨hp.safe,hp.cost,hp.peak,f _ (p.extends_tape s) _ hp.post⟩

theorem bind' (hp : Checks s p c H P) (hc : c+d ≤ e) (hh : H ≤ G)
    (f : ∀ t, s ≤ t → ∀ a, P t a → Checks t (q a) d G R) : Checks s (p >>= q) e G R := by
  have hq := f _ (p.extends_tape s) _ hp.post
  constructor <;> rw [Job.run_bind]
  · exact ⟨hp.safe,hq.safe⟩
  · exact (Nat.add_le_add hp.cost hq.cost).trans hc
  · exact max_le (hp.peak.trans hh) hq.peak
  · exact hq.post

theorem bind (hp : Checks s p c H P)
    (f : ∀ t, s ≤ t → ∀ a, P t a → Checks t (q a) d G R) :
    Checks s (p >>= q) (c+d) (max H G) R :=
  hp.bind' le_rfl (le_max_left _ _) fun t st a h =>
    (f t st a h).mono le_rfl (le_max_right _ _)

theorem visit (s : Tape F) (H : ℕ) :
    Checks s Job.visit 4 H (fun _ _ => True) :=
  ⟨⟨trivial,trivial⟩,le_rfl,Nat.zero_le _,trivial⟩

variable {x y : Slot} {v w : F}

theorem isZero (a : s.Val x v b) (H : ℕ) :
    Checks s (Job.isZero x) 4 H (fun _ r => r = true ↔ v = 0) := by
  refine ⟨⟨a.valid,trivial⟩,le_rfl,Nat.zero_le _,?_⟩
  change decide (s.read x = 0) = true ↔ _
  rw [a.eq, decide_eq_true_iff]

theorem nz (a : s.Val x v b) (H : ℕ) :
    Checks s (Job.nz x) 4 H (fun _ r => r = true ↔ v ≠ 0) := by
  refine ⟨⟨a.valid,trivial⟩,le_rfl,Nat.zero_le _,?_⟩
  change (!decide (s.read x = 0)) = true ↔ _
  simp [a.eq]

private theorem arithmetic (op : Gate) (a : s.Val x v b) (a' : s.Val y w b')
    (safe : op = .div → w ≠ 0) (small : ht (op.eval v w) ≤ H) :
    Checks s (.gate op x y Job.ret) 6 H (fun t z => t.Val z (op.eval v w) H) := by
  constructor <;> simp only [Job.run,Outcome.before,a.eq,a'.eq]
  · exact ⟨⟨a.valid,a'.valid,safe⟩,trivial⟩
  · exact le_rfl
  · exact max_le small (Nat.zero_le _)
  · exact s.last _ small

theorem add (a : s.Val x v b) (a' : s.Val y w b') :
    Checks s (Job.add x y) 6 (b+b'+1) (fun t z => t.Val z (v + w) (b+b'+1)) :=
  arithmetic .add a a' (by simp) ((Height.add _ _).trans
    (Nat.add_le_add_right (Nat.add_le_add a.bound a'.bound) _))

theorem sub (a : s.Val x v b) (a' : s.Val y w b') :
    Checks s (Job.sub x y) 6 (b+b'+1) (fun t z => t.Val z (v - w) (b+b'+1)) :=
  arithmetic .sub a a' (by simp) ((Height.sub _ _).trans
    (Nat.add_le_add_right (Nat.add_le_add a.bound a'.bound) _))

theorem mul (a : s.Val x v b) (a' : s.Val y w b') :
    Checks s (Job.mul x y) 6 (b+b'+1) (fun t z => t.Val z (v * w) (b+b'+1)) :=
  arithmetic .mul a a' (by simp) ((Height.mul _ _).trans
    (Nat.add_le_add_right (Nat.add_le_add a.bound a'.bound) _))

theorem div (a : s.Val x v b) (a' : s.Val y w b') (nz : w ≠ 0) :
    Checks s (Job.div x y) 6 (b+b'+1) (fun t z => t.Val z (v / w) (b+b'+1)) :=
  arithmetic .div a a' (fun _ => nz) ((Height.div _ _).trans
    (Nat.add_le_add_right (Nat.add_le_add a.bound a'.bound) _))

theorem inv (a : s.Val x v b) (nz : v ≠ 0) :
    Checks s (Job.inv x) 6 (b+1) (fun t z => t.Val z v⁻¹ (b+1)) := by
  simpa only [Job.inv,Job.div,Gate.eval,one_div] using
    arithmetic (H := b+1) .div s.one a (fun _ => nz) (by
      rw [Gate.eval,one_div]
      exact (Height.inv _).trans (Nat.add_le_add_right a.bound _))

theorem neg (a : s.Val x v b) :
    Checks s (Job.neg x) 6 b (fun t z => t.Val z (-v) b) := by
  simpa only [Job.neg,Job.sub,Gate.eval,zero_sub] using
    arithmetic (H := b) .sub s.zero a (by simp) (by
      rw [Gate.eval,zero_sub]
      exact (Height.neg _).trans a.bound)
end Checks
end SymbolicRank.Uniform
