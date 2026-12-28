import GMP.Near.Sample.Cover

/-!
# Sweep events of the sampled cluster tree

Every retained interval opens once and closes once. At a common key
we close before opening, and perform lookups last. The fourth digit
breaks ties by depth, reversed for exits.
-/

namespace GMP.Near.Virtual

open GMP.Cluster GMP.Cost GMP.Shell GMP.Reduction.ArrayCode
open GMP.Near.Sample

abbrev Params := (ℕ × ℕ × ℕ) × Store × Tape × Tape

def enter (u : ℕ) := 2*u
def leave (u : ℕ) := 2*u+1
def probe (a : Tape) (j : ℕ) := 2*a.size+j
def events (a q : Tape) := 2*a.size+q.size
def radix (R K H : ℕ) := R+K+H+4

def beginKey (s : Store) (a : Tape) (u : ℕ) : Radix.Key :=
  let z := node s (idAt a u)
  (owner a u,2*z.first-1,1,z.depth)

def endKey (s : Store) (a : Tape) (H u : ℕ) : Radix.Key :=
  let z := node s (idAt a u)
  (owner a u,2*z.past-2,0,H-z.depth)

def probeKey (q : Tape) (j : ℕ) : Radix.Key :=
  ((item q j).1,(item q j).2,2,0)

def stamp (s : Store) (a q : Tape) (R H e : ℕ) : Radix.Key :=
  if e < 2*a.size then
    let u := e/2
    if idAt a u = 0 then (R,0,0,0)
    else if e%2 = 0 then beginKey s a u else endKey s a H u
  else probeKey q (e-2*a.size)

def dimensions (p : Params) :=
  Cost.bind (size p.2.2.1) fun m =>
  Cost.bind (size p.2.2.2) fun n =>
  Cost.bind (Cost.mul 2 m) fun t =>
  Cost.bind (Cost.add t n) fun count =>
  Cost.bind (Cost.add p.1.1 p.1.2.1) fun r =>
  Cost.bind (Cost.add r p.1.2.2) fun rh =>
  Cost.bind (Cost.add rh 4) fun B =>
  ret (count,B)

def boundary (s : Store) (R H e : ℕ) (x : Token) : Run Radix.Key :=
  branch (Cost.eq x.2 0) (fun _ => ret (R,0,0,0)) fun _ =>
  Cost.bind (treeNode s x.2) fun v =>
  Cost.bind (Cost.mod e 2) fun bit =>
  branch (Cost.eq bit 0)
    (fun _ =>
      Cost.bind (Cost.mul 2 v.first) fun c =>
      Cost.bind (Cost.sub c 1) fun low =>
      ret (x.1,low,1,v.depth))
    (fun _ =>
      Cost.bind (Cost.mul 2 v.past) fun c =>
      Cost.bind (Cost.sub c 2) fun high =>
      Cost.bind (Cost.sub H v.depth) fun d =>
      ret (x.1,high,0,d))

def readStamp (p : Params) (e : ℕ) :=
  Cost.bind (size p.2.2.1) fun m =>
  Cost.bind (Cost.mul 2 m) fun cap =>
  branch (Cost.lt e cap)
    (fun _ =>
      Cost.bind (Cost.div e 2) fun u =>
      Cost.bind (Cost.read p.2.2.1 u (0,0)) fun x =>
      boundary p.2.1 p.1.1 p.1.2.2 e x)
    (fun _ =>
      Cost.bind (Cost.sub e cap) fun j =>
      Cost.bind (Cost.read p.2.2.2 j (0,0)) fun x =>
      ret (x.1,x.2,2,0))

def order (p : Params) :=
  Cost.bind (dimensions p) fun z => Radix.sort z.1 z.2 (readStamp p)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem exprBoundary : Expr F (fun z : Store × ℕ × ℕ × ℕ × Token =>
    boundary z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by certify_cost

theorem readsStamp : Reads F readStamp := by
  unfold Reads readStamp
  apply letExpr
  · certify_cost
  apply letExpr
  · certify_cost
  apply Expr.branch
  · certify_cost
  · apply letExpr
    · certify_cost
    apply letExpr
    · certify_cost
    have v : View F (fun z : ((((Params × ℕ) × ℕ) × ℕ) × ℕ) × Token =>
      (z.1.1.1.1.1.2.1,z.1.1.1.1.1.1.1,z.1.1.1.1.1.1.2.2,z.1.1.1.1.2,z.2)) := by certify_cost
    exact .input v exprBoundary
  certify_cost

theorem dropLast {X Y Z : Type} {g : X × Y → Run Z}
    (h : Checked F (fun z => keep z (g z))) :
    Checked F (fun z => keep z.1 (g z)) := by
  have out := Checked.output h (.split .fst .arg)
  exact out

theorem checkedSorted {X : Type} {f : X → Generator Radix.Key} (h : Reads F f) :
    Checked F (fun z : X × Token => keep z.1 (Radix.sort z.2.1 z.2.2 (f z.1))) := by
  have work := Radix.checkedSort (n := fun z : X × Token => z.2.1) (B := fun z => z.2.2)
    (.fst (.snd .arg)) (.snd (.snd .arg)) (h.focus (.fst .arg))
  exact dropLast (g := fun z : X × Token => Radix.sort z.2.1 z.2.2 (f z.1)) work

theorem checkedOrder : Checked F (fun p => keep p (order p)) := by
  unfold order
  apply letKeep
  · certify_cost
  exact checkedSorted readsStamp

end Syntax

variable {s : Store} {a q : Tape} {R N K H u v i j e : ℕ}

theorem enter_lt (hu : Live a u) (q : Tape) : enter u < events a q := by
  have := hu.bound
  unfold enter events
  omega

theorem leave_lt (hu : Live a u) (q : Tape) : leave u < events a q := by
  have := hu.bound
  unfold leave events
  omega

theorem probe_lt (a : Tape) (hj : j < q.size) : probe a j < events a q :=
  Nat.add_lt_add_left hj _

theorem stamp_enter (s : Store) (q : Tape) (R H : ℕ) (hu : Live a u) :
    stamp s a q R H (enter u) = beginKey s a u := by
  have lt := hu.bound
  rw [stamp,enter,ite_eq_left (by omega)]
  dsimp only
  rw [show 2*u/2 = u by omega,ite_eq_right hu,ite_eq_left (by omega)]

theorem stamp_leave (s : Store) (q : Tape) (R H : ℕ) (hu : Live a u) :
    stamp s a q R H (leave u) = endKey s a H u := by
  have lt := hu.bound
  rw [stamp,leave,ite_eq_left (by omega)]
  dsimp only
  rw [show (2*u+1)/2 = u by omega,ite_eq_right hu,ite_eq_right (by omega)]

theorem stamp_probe (s : Store) (a q : Tape) (R H j : ℕ) :
    stamp s a q R H (probe a j) = probeKey q j := by
  rw [stamp,probe,ite_eq_right (by omega),Nat.add_sub_cancel_left]

end GMP.Near.Virtual
