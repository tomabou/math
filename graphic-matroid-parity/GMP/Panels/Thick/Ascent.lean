import GMP.Panels.Thick.Tables
import GMP.Panels.Thick.Linear
import GMP.Panels.Schedule.CutRows

/-!
# Binary lifting and the first true test on an ancestor chain
-/

namespace GMP.Panels.Thick.Lift

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset Function

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


/-!
# Ancestors at powers of two in a scalar table
-/

def jump (s : Sparse) (n d i : ℕ) := s.value (d*n+i)

def UpTo (f : ℕ → ℕ) (n r : ℕ) (s : Sparse) :=
  ∀ d i, i < n → d*n+i < r → jump s n d i = f^[2^d] i

def calcAt (f : ℕ → ℕ) (n : ℕ) (s : Sparse) (d i : ℕ) :=
  if d = 0 then f i else jump s n (d-1) (jump s n (d-1) i)

def assign (f : ℕ → ℕ) (n p : ℕ) (s : Sparse) :=
  put s p (calcAt f n s (p/n) (p%n))

def build (f : ℕ → ℕ) (n h : ℕ) :=
  Micro.sweep (assign f n) (blank (h*n)) (h*n)

variable {f : ℕ → ℕ} {d p r : ℕ}

theorem iterate_bounded (bounded : ∀ i < n, f i < n) (i : ℕ) (hi : i < n) (d : ℕ) :
    f^[d] i < n := by
  induction d with
  | zero => exact hi
  | succ d ih => rw [iterate_succ_apply']; exact bounded _ ih

theorem calcAt_value (bounded : ∀ i < n, f i < n) (hi : i < n)
    (sub : UpTo f n (d*n+i) s) : calcAt f n s d i = f^[2^d] i := by
  cases d with
  | zero => rfl
  | succ d =>
    have ok (j) (hj : j < n) : d*n+j < (d+1)*n+i := by rw [Nat.succ_mul]; omega
    rw [calcAt,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
      sub _ _ hi (ok _ hi),sub _ _ (iterate_bounded bounded _ hi _) (ok _ (iterate_bounded bounded _ hi _)),
      pow_succ,Nat.mul_two,iterate_add_apply]

theorem UpTo.next (bounded : ∀ i < n, f i < n)
    (ready : UpTo f n p s) (space : p < s.size) :
    UpTo f n (p+1) (assign f n p s) := by
  intro d i hi bound
  rw [assign,jump,put,Sparse.value_setAt space]
  split
  next eq =>
    subst p
    have quot : (d*n+i) / n = d := by
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (show 0 < n by omega),Nat.div_eq_of_lt hi,zero_add]
    have rest : (d*n+i)%n = i := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
    rw [quot,rest,calcAt_value bounded hi ready]
  exact ready d i hi (by omega)

theorem build_spec (f : ℕ → ℕ) (n h : ℕ) (bounded : ∀ i < n, f i < n) :
    UpTo f n (h*n) (build f n h) := by
  refine (sweep_spec (g := assign f n) (s := blank (h*n)) (n := h*n)
    (fun p s => s.size = h*n ∧ UpTo f n p s) ⟨rfl,fun _ _ _ e => (Nat.not_lt_zero _ e).elim⟩
    (fun p h z u => ⟨by rw [assign,put_size,u.1],u.2.next bounded (by rw [u.1]; exact h)⟩)).2

structure Standard (f : ℕ → ℕ) (n h : ℕ) (s : Sparse) : Prop where
  bounded : ∀ i < n, f i < n
  covers : ∀ d < h, ∀ i < n, jump s n d i = f^[2^d] i

theorem standard (bounded : ∀ i < n, f i < n) : Standard f n h (build f n h) := by
  refine ⟨bounded,fun d hd i hi => build_spec _ _ _ bounded d i hi ?_⟩
  have lim := Nat.mul_le_mul_right n hd
  rw [Nat.succ_mul] at lim
  omega
end GMP.Panels.Thick.Lift

namespace GMP.Panels.Thick.Lift

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset Function

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


variable {f : ℕ → ℕ} {d p r : ℕ} {test : ℕ → Bool}

structure Boundary (f : ℕ → ℕ) (test : ℕ → Bool) (x y d : ℕ) : Prop where
  exact : f^[d] x = y
  split : ∀ i, test (f^[i] x) = true ↔ d ≤ i

theorem Boundary.succ (b : Boundary f test (f x) y d) (off : test x ≠ true) :
    Boundary f test x y (d+1) := by
  refine ⟨by rw [iterate_succ_apply,b.exact],?_⟩
  rintro (_|i)
  · simp [off]
  rw [iterate_succ_apply,b.split,Nat.succ_le_succ_iff]

def step (test : ℕ → Bool) (n h : ℕ) (s : Sparse) (i x : ℕ) :=
  let z := jump s n (h-i-1) x
  if test z then x else z

def crawl (test : ℕ → Bool) (n h : ℕ) (s : Sparse) (x : ℕ) :=
  Micro.sweep (step test n h s) x h

def locate (f : ℕ → ℕ) (test : ℕ → Bool) (n h : ℕ) (s : Sparse) (x : ℕ) :=
  let z := crawl test n h s x
  if test x then (x,0) else (f z,z)

theorem Boundary.crawl (b : Boundary f test x y d) (st : Standard f n h s)
    (lt : x < n) (cap : d ≤ 2^h) (pos : 0 < d) :
    Lift.crawl test n h s x = f^[d-1] x := by
  let good := fun i z => ∃ k, z = f^[k] x ∧ k < d ∧ d ≤ k+2^(h-i)
  have hh : good h (Lift.crawl test n h s x) := by
    refine sweep_spec good ⟨0,rfl,pos,by simpa using cap⟩ ?_
    rintro i hi z ⟨k,rfl,before,near⟩
    have idx : h-i-1 < h := by omega
    have eq : h-(i+1) = h-i-1 := by omega
    have pow : 2^(h-i) = 2^(h-i-1)+2^(h-i-1) := by
      nth_rw 1 [show h-i = (h-i-1)+1 by omega]
      rw [pow_succ,Nat.mul_two]
    rw [step,st.covers _ idx _ (iterate_bounded st.bounded _ lt _),← iterate_add_apply]
    split
    next stay =>
      rw [b.split] at stay
      exact ⟨k,rfl,before,by rw [eq]; omega⟩
    next forward =>
      rw [b.split] at forward
      exact ⟨_,rfl,by omega,by rw [eq]; omega⟩
  obtain ⟨k,ret,bd,lim⟩ := hh
  rw [Nat.sub_self,pow_zero] at lim
  rwa [show d-1 = k by omega]

theorem Boundary.answer (b : Boundary f test x y d) (st : Standard f n h s)
    (lt : x < n) (cap : d ≤ 2^h) :
    locate f test n h s x = (y,if d = 0 then 0 else f^[d-1] x) := by
  have start := b.split 0
  rw [iterate_zero_apply] at start
  cases d with
  | zero =>
    rw [locate,ite_eq_left (start.mpr le_rfl),ite_eq_left rfl]
    exact congrArg (fun j => (j,0)) b.exact
  | succ d =>
    rw [locate,ite_eq_right (fun u => Nat.not_succ_le_zero d (start.mp u)),
      b.crawl st lt cap (Nat.succ_pos _),ite_eq_right (Nat.succ_ne_zero _),
      Nat.add_sub_cancel,← iterate_succ_apply' f d x,b.exact]
end GMP.Panels.Thick.Lift

namespace GMP.Panels.Thick.Lift

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset Function

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


variable {w n h a : X → ℕ} {s : X → Sparse} {f : X → ℕ → ℕ} {test : X → ℕ → Bool}

abbrev Cursor (X : Type) := X × ℕ × ℕ

def stepCode (size : Code w n) (height : Code w h) (data : View Bit s)
    (check : Code (fun z : X × ℕ => w z.1) (fun z => test z.1 z.2)) :
    Code (fun z : Cursor X => w z.1)
      (fun z => step (test z.1) (n z.1) (h z.1) (s z.1) z.2.1 z.2.2) := by
  let address := ((size.left (ℕ × ℕ)).both (height.left (ℕ × ℕ))).after
    (g := fun z : Cursor X × ℕ × ℕ => (z.2.2-z.1.2.1-1)*z.2.1+z.1.2.2) (by fixed_formula)
  let dest := address.atField (.comp (.fst .arg) data)
  let flag : Code (fun z : Cursor X × ℕ => w z.1.1) (fun z => test z.1.1 z.2) :=
    check.refocus (front := fun z : Cursor X × ℕ => (z.1.2,z.1.1,z.2))
      (rear := fun z => ((z.2.1,z.1),z.2.2)) (by certify_cost) (by certify_cost)
      (fun _ => rfl) (fun _ => le_rfl)
  exact dest.bind (flag.after (g := fun z => if z.2 then z.1.1.2.2 else z.1.2) (by fixed_formula))

def locator (size : Code w n) (height : Code w h) (short : Poly w h) (data : View Bit s)
    (parent : Formula Bit (fun z : X × ℕ => f z.1 z.2))
    (check : Code (fun z : X × ℕ => w z.1) (fun z => test z.1 z.2)) (start : Code w a) :
    Code w (fun x => locate (f x) (test x) (n x) (h x) (s x) (a x)) := by
  let walk := height.loop short start (stepCode size height data check)
  let result := (start.both (start.bind check)).both (walk.both (walk.after parent))
  exact result.map (g := fun z => if z.1.2 then (z.1.1,0) else (z.2.2,z.2.1)) (by fixed_formula)
end GMP.Panels.Thick.Lift

namespace GMP.Panels.Thick.Lift

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset Function

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}


def parent (c : Ancestry.Charts) (i : ℕ) := (Ancestry.cut c i).parent

def issue (z : ((Ancestry.Charts × ℕ) × Sparse)) :=
  let n := z.1.1.1.size
  (z.1.2,calcAt (parent z.1.1) n z.2 (z.1.2/n) (z.1.2%n))

def addressRead {s : X → Sparse} {k : X → ℕ} (v : View Bit s) (q : Formula Bit k) :
    Formula Bit (fun z => (s z).value (k z)) :=
  q.save (Formula.focus (h := fun z : X × ℕ => (s z.1,z.2))
    (.pair (.comp (.fst .arg) v) (.snd .arg)) Geo.readFormula)

def issueFormula : Formula Bit issue := by
  let X := (Ancestry.Charts × ℕ) × Sparse
  let base (z : X) := (z.1.2 / z.1.1.1.size - 1) * z.1.1.1.size
  let first : Formula Bit (fun z : X => base z + z.1.2 % z.1.1.1.size) := by
    unfold base
    fixed_formula
  let next := addressRead (s := Prod.snd) (.snd .arg) first
  let addr := next.save (e := fun z : X × ℕ => base z.1 + z.2) (by unfold base; fixed_formula)
  let final := addressRead (s := Prod.snd) (.snd .arg) addr
  let finish : Formula Bit (fun z : X × ℕ =>
      (z.1.1.2, if z.1.1.2 / z.1.1.1.1.size = 0 then
        parent z.1.1.1 (z.1.1.2 % z.1.1.1.1.size) else z.2)) := by
    unfold parent Ancestry.cut Ancestry.CutAt.parent Ancestry.CutAt.blank
    fixed_formula
  exact final.save finish

def rawSize (c : Ancestry.Charts) := c.1.size
def sizeFormula : Formula Bit rawSize := by unfold rawSize; fixed_formula

def plan (h : ℕ) (c : Ancestry.Charts) := build (parent c) c.1.size h

def planCode {w h : X → ℕ} {c : X → Ancestry.Charts}
    (height : Code w h) (small : Poly w h) (view : View Bit c) :
    Linear w (fun x => (c x).1.size) (fun x => plan (h x) (c x)) := by
  let size := Code.fixed w (Formula.focus view sizeFormula)
  let cap := height.mul size
  let call : View Bit (fun z : (X × ℕ) × Sparse => ((c z.1.1,z.1.2),z.2)) :=
    .pair (.pair (.comp (.fst (.fst .arg)) view) (.snd (.fst .arg))) (.snd .arg)
  let act : Edit (fun z : X × ℕ => w z.1)
      (fun z => assign (parent (c z.1.1)) (c z.1.1).1.size z.1.2 z.2) :=
    .write (.fixed _ (Formula.focus call issueFormula))
  refine (Linear.build (Linear.reserve cap) cap act).stretch (small.plus 1) ?_
  intro x
  change h x * (c x).1.size + 1 ≤ (h x+1)*((c x).1.size+1)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_succ]; omega
end GMP.Panels.Thick.Lift
