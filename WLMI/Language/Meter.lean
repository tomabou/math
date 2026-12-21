import WLMI.Language.Model

/-! # Composition rules proved from the interpreter -/
noncomputable section
namespace WLMI.Model.Build
open Finset
variable {K X Y Z U : Type} [Field K] [DecidableEq K]
  {a b c n : ℕ}

def atom {f : X → Y} (op : Atom K f) : Build K f 2 :=
  ⟨.atom op,fun x => by rw [Cmd.run]; exact ⟨rfl,op.ticks_le⟩⟩

def limit {f : X → Y} (p : Build K f a) (h : a ≤ b) : Build K f b :=
  ⟨p.program,fun x => ⟨(p.spec x).1,(p.spec x).2.trans h⟩⟩

def equal {f g : X → Y} (p : Build K f a) (h : ∀ x, f x = g x) : Build K g a :=
  ⟨p.program,fun x => ⟨(p.spec x).1.trans (h x),(p.spec x).2⟩⟩

def seq {f : X → Y} {g : Y → Z} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => g (f x)) (a+b) := by
  refine ⟨.seq p.program q.program, fun x => ?_⟩
  rw [Cmd.run]
  simp only [addCost,(p.spec x).1]
  exact ⟨(q.spec _).1,Nat.add_le_add (p.spec _).2 (q.spec _).2⟩

def pair {f : X → Y} {g : X → Z} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => (f x,g x)) (a+b+1) := by
  refine ⟨.pair p.program q.program, fun x => ?_⟩
  rw [Cmd.run]
  exact ⟨Prod.ext (p.spec _).1 (q.spec _).1,
    Nat.add_le_add_right (Nat.add_le_add (p.spec _).2 (q.spec _).2) _⟩

def share {f : X → Y} {g : X → Y → Z} (p : Build K f a)
    (q : Build K (fun z : X × Y => g z.1 z.2) b) :
    Build K (fun x => g x (f x)) (2+a+1+b) :=
  seq (pair (atom .copy) p) q

def branch {p : X → Bool} {f g : X → Y} (pc : Build K p a)
    (tc : Build K f b) (ec : Build K g c) :
    Build K (fun x => if p x then f x else g x) (a+1+max b c) := by
  refine ⟨.branch pc.program tc.program ec.program, fun x => ?_⟩
  simp only [Cmd.run,addCost,(pc.spec x).1]
  have hp := (pc.spec x).2
  split
  · exact ⟨(tc.spec x).1, Nat.add_le_add (Nat.add_le_add_right hp _) ((tc.spec x).2.trans
      (le_max_left _ _))⟩
  · exact ⟨(ec.spec x).1, Nat.add_le_add (Nat.add_le_add_right hp _) ((ec.spec x).2.trans
      (le_max_right _ _))⟩

def cond {p : X → Prop} [DecidablePred p] {f g : X → Y}
    (pc : Build K (fun x => decide (p x)) a) (tc : Build K f b) (ec : Build K g c) :
    Build K (fun x => if p x then f x else g x) (a+1+max b c) :=
  (branch pc tc ec).equal fun _ => by simp

def casesO {p : X → Option Y} {f : X → Z} {g : X → Y → Z}
    (pc : Build K p a) (tc : Build K f b) (ec : Build K (fun z : X × Y => g z.1 z.2) c) :
    Build K (fun x => match p x with | none => f x | some y => g x y) (a+2+max b c) := by
  refine ⟨.option pc.program tc.program ec.program, fun x => ?_⟩
  simp only [Cmd.run,addCost,(pc.spec x).1]
  have hp := (pc.spec x).2
  cases p x with
  | none => exact ⟨(tc.spec x).1, Nat.add_le_add (Nat.add_le_add_right hp _) ((tc.spec x).2.trans
      (le_max_left _ _))⟩
  | some y => exact ⟨(ec.spec (x,y)).1, Nat.add_le_add (Nat.add_le_add_right hp _)
      ((ec.spec (x,y)).2.trans (le_max_right _ _))⟩

def casesS {p : X → Y ⊕ Z} {f : X → Y → U} {g : X → Z → U}
    (pc : Build K p a) (tc : Build K (fun z : X × Y => f z.1 z.2) b)
    (ec : Build K (fun z : X × Z => g z.1 z.2) c) :
    Build K (fun x => match p x with | .inl y => f x y | .inr z => g x z) (a+2+max b c) := by
  refine ⟨.sum pc.program tc.program ec.program, fun x => ?_⟩
  simp only [Cmd.run,addCost,(pc.spec x).1]
  have hp := (pc.spec x).2
  cases p x with
  | inl y => exact ⟨(tc.spec (x,y)).1, Nat.add_le_add (Nat.add_le_add_right hp _)
      ((tc.spec (x,y)).2.trans (le_max_left _ _))⟩
  | inr z => exact ⟨(ec.spec (x,z)).1, Nat.add_le_add (Nat.add_le_add_right hp _)
      ((ec.spec (x,z)).2.trans (le_max_right _ _))⟩

def table {f : X → Fin n → Y} (p : Build K (fun z : X × Fin n => f z.1 z.2) a) :
    Build K f (1+n*(a+3)) := by
  refine ⟨.table n p.program,fun x => ?_⟩
  simp only [Cmd.run,tableRun]
  refine ⟨funext (fun i => (p.spec (x,i)).1), Nat.add_le_add_left ?_ _⟩
  simpa using sum_le_sum (s := univ) (fun i _ => Nat.add_le_add_right (p.spec (x,i)).2 3)

theorem fold_spec {f : Fin n → Y → Y × ℕ} {g : Fin n → Y → Y}
    {v : Y × ℕ} {y : Y} (hv : v.1 = y ∧ v.2 ≤ a)
    (hf : ∀ i u, (f i u).1 = g i u ∧ (f i u).2 ≤ b) (xs : List (Fin n)) :
    (foldRun f v xs).1 = xs.foldr g y ∧ (foldRun f v xs).2 ≤ a + xs.length*(b+3) := by
  induction xs with
  | nil => simpa [foldRun] using hv
  | cons i xs ih =>
    change (f i (foldRun f v xs).1).1 = g i _ ∧
      (foldRun f v xs).2 + 3 + (f i (foldRun f v xs).1).2 ≤ _
    rw [List.length_cons,Nat.succ_mul,ih.1]
    exact ⟨(hf i _).1,by have := (hf i (xs.foldr g y)).2; omega⟩

def fold {f : X → Y} {g : X → Fin n → Y → Y} (p : Build K f a)
    (q : Build K (fun z : X × Fin n × Y => g z.1 z.2.1 z.2.2) b) :
    Build K (fun x => (List.finRange n).foldr (g x) (f x)) (1+(a+n*(b+3))) := by
  refine ⟨.fold n p.program q.program,fun x => ?_⟩
  rw [Cmd.run]
  have hh := fold_spec (f := fun i y => q.program.run (x,i,y)) (g := g x)
    (b := b) (p.spec x) (fun i y => q.spec (x,i,y)) (List.finRange n)
  exact ⟨hh.1, Nat.add_le_add_left (by simpa only [List.length_finRange] using hh.2) _⟩

theorem loop_spec {f : Y → (Y ⊕ Z) × ℕ} {g : Y → Y ⊕ Z}
    (hf : ∀ y, (f y).1 = g y ∧ (f y).2 ≤ b) (n : ℕ) (y : Y) :
    (loopRun f n y).1 = loop g n y ∧ (loopRun f n y).2 ≤ 1 + n*(b+3) := by
  induction n generalizing y with
  | zero => simp [loopRun,loop]
  | succ n ih =>
    simp only [loopRun,loop,addCost,Nat.succ_mul,(hf y).1]
    have hh := (hf y).2
    cases g y with
    | inr z => exact ⟨rfl,by dsimp; omega⟩
    | inl y' => exact ⟨(ih y').1, by have := (ih y').2; dsimp; omega⟩

def bounded {f : X → Y} {g : X → Y → Y ⊕ Z} (n : ℕ)
    (p : Build K f a) (q : Build K (fun z : X × Y => g z.1 z.2) b) :
    Build K (fun x => loop (g x) n (f x)) (a+1+(1+n*(b+3))) := by
  refine ⟨.repeatUntil n p.program q.program, fun x => ?_⟩
  rw [Cmd.run]
  simp only [addCost,(p.spec x).1]
  have hh := loop_spec (f := fun y => q.program.run (x,y)) (g := g x) (b := b)
    (fun y => q.spec (x,y)) n (f x)
  exact ⟨hh.1, Nat.add_le_add (Nat.add_le_add_right (p.spec x).2 _) hh.2⟩

end WLMI.Model.Build
end

/-! # Filling a fresh array by successive state transitions -/
noncomputable section
namespace WLMI.Model
variable {K X Y Z : Type} [Field K] [DecidableEq K] {a b : ℕ}

def produce (f : Y → Z × Y) : (n : ℕ) → Y → Fin n → Z
  | 0, _ => Fin.elim0
  | k+1, y => Fin.cons (f y).1 (produce f k (f y).2)

theorem stream_spec {f : Y → (Z × Y) × ℕ} {g : Y → Z × Y}
    (h : ∀ y, (f y).1 = g y ∧ (f y).2 ≤ b) (n : ℕ) (y : Y) :
    (streamRun f n y).1 = produce g n y ∧ (streamRun f n y).2 ≤ 1+n*(b+3) := by
  induction n generalizing y with
  | zero => exact ⟨rfl,by simp [streamRun]⟩
  | succ n ih =>
    simp only [streamRun,produce,(h y).1,(ih _).1,Nat.succ_mul]
    have := (h y).2
    have := (ih (g y).2).2
    exact ⟨trivial,by omega⟩

def Build.emit {f : X → Y} {g : X → Y → Z × Y} (n : ℕ)
    (p : Build K f a) (q : Build K (fun z : X × Y => g z.1 z.2) b) :
    Build K (fun x => produce (g x) n (f x)) (a+1+(1+n*(b+3))) := by
  refine ⟨.stream n p.program q.program,fun x => ?_⟩
  rw [Cmd.run]
  simp only [addCost,(p.spec x).1]
  have hh := stream_spec (f := fun y => q.program.run (x,y)) (g := g x) (b := b)
    (fun y => q.spec (x,y)) n (f x)
  exact ⟨hh.1,Nat.add_le_add (Nat.add_le_add_right (p.spec x).2 _) hh.2⟩

end WLMI.Model
end

/-! # Derived scalar operations and bounded scans -/
noncomputable section
namespace WLMI.Model.Build
variable {K X Y Z : Type} [Field K] [DecidableEq K] {a b c n : ℕ}
def proj₁ {f : X → Y × Z} (p : Build K f a) :
    Build K (fun x => (f x).1) (a+2) := p.seq (atom .fst)
def proj₂ {f : X → Y × Z} (p : Build K f a) :
    Build K (fun x => (f x).2) (a+2) := p.seq (atom .snd)
def read {f : X → Fin n → Y} {g : X → Fin n} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x (g x)) (a+b+1+2) := (p.pair q).seq (atom .read)
def some {f : X → Y} (p : Build K f a) :
    Build K (fun x => Option.some (f x)) (a+2) := p.seq (atom .some)
def left {f : X → Y} (p : Build K f a) :
    Build K (fun x => (Sum.inl (f x) : Y ⊕ Z)) (a+2) := p.seq (atom .left)
def right {f : X → Z} (p : Build K f a) :
    Build K (fun x => (Sum.inr (f x) : Y ⊕ Z)) (a+2) := p.seq (atom .right)
def mapO {p : X → Option Y} {g : X → Y → Z}
    (pc : Build K p a) (ec : Build K (fun z : X × Y => g z.1 z.2) b) :
    Build K (fun x => (p x).map (g x)) (a+2+max 2 (b+2)) :=
  (casesO (g := fun x y => Option.some (g x y)) pc (atom .nil) (some ec)).equal
    fun x => by cases p x <;> rfl
def getD {p : X → Option Y} {g : X → Y} (pc : Build K p a) (gc : Build K g b) :
    Build K (fun x => (p x).getD (g x)) (a+2+max b 2) :=
  (casesO (g := fun _ y => y) pc gc (atom .snd)).equal fun x => by cases p x <;> rfl
def empty {f : X → Option Y} (p : Build K f a) :
    Build K (fun x => decide (f x = none)) (a+2+max 2 2) :=
  (casesO (g := fun _ _ => false) p (atom .yes) (atom .no)).equal fun x => by cases f x <;> rfl
def join {p : X → Option (Option Y)} (pc : Build K p a) :
    Build K (fun x => (p x).join) (a+2+max 2 2) :=
  (casesO (g := fun _ y => y) pc (atom .nil) (atom .snd)).equal fun x => by cases p x <;> rfl
def ntag {f : X → Fin n} {g : X → Fin n} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x = g x)) (a+b+1+2) := (p.pair q).seq (atom .feq)
def isLabel {f : X → Option (Fin n)} {g : X → Fin n} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x = Option.some (g x))) (a+2+max 2 (2+(2+b)+1+2)) :=
  (casesO (g := fun x y => decide (y = g x)) p (atom .no)
    (ntag (atom .snd) ((atom .fst).seq q))).equal fun x => by
      cases f x <;> simp
def isZero {f : X → K} (p : Build K f a) :
    Build K (fun x => decide (f x = 0)) (a+2) := p.seq (atom .test)
def rle {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x ≤ g x)) (a+b+1+2) := (p.pair q).seq (atom .le)
def nEq {f g : X → ℕ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x = g x)) (a+b+1+2) := (p.pair q).seq (atom .neq)
def nadd {f g : X → ℕ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x + g x) (a+b+1+2) := (p.pair q).seq (atom .nadd)
def radd {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x + g x) (a+b+1+2) := (p.pair q).seq (atom .add)
def rsub {f g : X → ℝ} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x - g x) (a+b+1+2) := (p.pair q).seq (atom .sub)
def kadd {f g : X → K} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x + g x) (a+b+1+2) := (p.pair q).seq (atom .kadd)
def ksub {f g : X → K} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x - g x) (a+b+1+2) := (p.pair q).seq (atom .ksub)
def kmul {f g : X → K} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x * g x) (a+b+1+2) := (p.pair q).seq (atom .kmul)
def kdiv {f g : X → K} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x / g x) (a+(b+2)+1+2) :=
  (kmul p (q.seq (atom .kinv))).equal fun _ => (div_eq_mul_inv ..).symm
def key0 : Build K (fun _ : X => (0 : Key)) 7 :=
  ((atom .zero).pair (atom .izero)).seq (atom .pack)
def pricing {f : X → ℝ} (p : Build K f a) :
    Build K (fun x => price (f x)) (a+2+1+2) := (p.pair (atom .izero)).seq (atom .pack)
def bidding {f : X → ℝ} (p : Build K f a) :
    Build K (fun x => bid (f x)) (a+2+1+2) := (p.pair (atom .ionem)).seq (atom .pack)
def realPart {f : X → Key} (p : Build K f a) :
    Build K (fun x => real (f x)) (a+2+2) := (p.seq (atom .unpack)).proj₁
def intPart {f : X → Key} (p : Build K f a) :
    Build K (fun x => hops (f x)) (a+2+2) := (p.seq (atom .unpack)).proj₂
def plusKey : Build K (fun p : Key × Key => p.1+p.2) 33 :=
  (pair (radd (atom .fst).realPart (atom .snd).realPart)
    ((pair (atom .fst).intPart (atom .snd).intPart).seq (atom .iadd))).seq (atom .pack)
def subKey : Build K (fun p : Key × Key => p.1-p.2) 33 :=
  (pair (rsub (atom .fst).realPart (atom .snd).realPart)
    ((pair (atom .fst).intPart (atom .snd).intPart).seq (atom .isub))).seq (atom .pack)
def keyTest : Build K (fun p : Key × Key => decide (p.1 ≤ p.2)) 47 := by
  let r1 : Build K (fun p : Key × Key => real p.1) 6 := (atom .fst).realPart
  let r2 : Build K (fun p : Key × Key => real p.2) 6 := (atom .snd).realPart
  let a := (r1.pair r2).seq (atom .lt)
  let b := (r2.pair r1).seq (atom .lt)
  let c : Build K (fun p : Key × Key => decide (hops p.1 ≤ hops p.2)) 15 :=
    ((pair (atom .fst).intPart (atom .snd).intPart).seq (atom .ile))
  apply (branch a (atom .yes) (branch b (atom .no) c)).equal
  intro p
  simp only [Prod.Lex.le_iff,real,hops]
  rcases lt_trichotomy (ofLex p.1).1 (ofLex p.2).1 with h|h|h
  · simp [h]
  · simp [h]; exact decide_eq_decide.mpr Iff.rfl
  · simp [h,h.ne']; exact decide_eq_decide.mpr Iff.rfl
def keyPlus {f g : X → Key} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x + g x) (a+b+1+33) := (p.pair q).seq plusKey
def keySub {f g : X → Key} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => f x - g x) (a+b+1+33) := (p.pair q).seq subKey
def keyCmp {f g : X → Key} (p : Build K f a) (q : Build K g b) :
    Build K (fun x => decide (f x ≤ g x)) (a+b+1+47) := (p.pair q).seq keyTest

end WLMI.Model.Build
end

/-!
# Bounds depending on the input of a subroutine

The command still computes the value and the cost. A meter only certifies
an inequality. In particular the budget is never read by the interpreter.
-/
noncomputable section
namespace WLMI.Model
variable {K X Y Z U : Type} [Field K] [DecidableEq K] {a b c : ℕ}

structure Meter (K : Type) [Field K] [DecidableEq K] (f : X → Y) (cost : X → ℕ) where
  program : Cmd K X Y
  spec : ∀ x, (program.run x).1 = f x ∧ (program.run x).2 ≤ cost x

def Build.meter {f : X → Y} (p : Build K f a) : Meter K f (fun _ => a) :=
  ⟨p.program,p.spec⟩

namespace Meter
variable {f : X → Y} {g : Y → Z} {t : X → ℕ} {u : Y → ℕ}

def weaken (p : Meter K f t) {s : X → ℕ} (h : ∀ x, t x ≤ s x) : Meter K f s :=
  ⟨p.program,fun x => ⟨(p.spec x).1,(p.spec x).2.trans (h x)⟩⟩

def equal (p : Meter K f t) {h : X → Y} (e : ∀ x, f x = h x) : Meter K h t :=
  ⟨p.program,fun x => ⟨(p.spec x).1.trans (e x),(p.spec x).2⟩⟩

def seq (p : Meter K f t) (q : Meter K g u) :
    Meter K (fun x => g (f x)) (fun x => t x + u (f x)) := by
  refine ⟨.seq p.program q.program,fun x => ?_⟩
  simp only [Cmd.run,addCost,(p.spec x).1]
  exact ⟨(q.spec _).1,Nat.add_le_add (p.spec x).2 (q.spec _).2⟩

def pair (p : Meter K f t) {g : X → Z} {s : X → ℕ} (q : Meter K g s) :
    Meter K (fun x => (f x,g x)) (fun x => t x+s x+1) := by
  refine ⟨.pair p.program q.program,fun x => ?_⟩
  rw [Cmd.run]
  exact ⟨Prod.ext (p.spec _).1 (q.spec _).1,
    Nat.add_le_add_right (Nat.add_le_add (p.spec _).2 (q.spec _).2) _⟩

def casesO {p : X → Option Y} {h : X → Z} {g : X → Y → Z}
    {s : X → ℕ} {k : X × Y → ℕ}
    (pc : Build K p a) (tc : Meter K h s) (ec : Meter K (fun z : X × Y => g z.1 z.2) k) :
    Meter K (fun x => match p x with | none => h x | some y => g x y)
      (fun x => a+2+match p x with | none => s x | some y => k (x,y)) := by
  refine ⟨.option pc.program tc.program ec.program,fun x => ?_⟩
  simp only [Cmd.run,addCost,(pc.spec x).1]
  have hp := Nat.add_le_add_right (pc.spec x).2 2
  cases p x with
  | none => exact ⟨(tc.spec _).1,Nat.add_le_add hp (tc.spec x).2⟩
  | some y => exact ⟨(ec.spec _).1,Nat.add_le_add hp (ec.spec (x,y)).2⟩

def branch {p : X → Bool} {g : X → Y} {s : X → ℕ}
    (pc : Build K p a) (tc : Meter K f t) (ec : Meter K g s) :
    Meter K (fun x => if p x then f x else g x)
      (fun x => a+1+if p x then t x else s x) := by
  refine ⟨.branch pc.program tc.program ec.program,fun x => ?_⟩
  simp only [Cmd.run,addCost,(pc.spec x).1]
  have hp := Nat.add_le_add_right (pc.spec x).2 1
  split
  · exact ⟨(tc.spec _).1,Nat.add_le_add hp (tc.spec _).2⟩
  · exact ⟨(ec.spec _).1,Nat.add_le_add hp (ec.spec _).2⟩

end Meter
end WLMI.Model
end
