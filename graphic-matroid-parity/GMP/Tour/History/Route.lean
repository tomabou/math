import GMP.Tour.History.Extend

/-!
# Moving between a snapshot and the initial order

For an increasing walk, take the largest binary interval that still
fits before the requested date. For a decreasing walk, discard the
least significant remaining bit. Each level uses at most one lookup.
No path or list of visited levels is allocated.
-/

namespace GMP.Tour.History

open GMP.Cost GMP.Reduction.ArrayCode

abbrev State := ℕ × ℕ × ℕ
abbrev Route := Bool × ℕ × ℕ × ℕ
abbrev Request := ℕ × ℕ × Bool

def forward (bits t i s w : ℕ) : Run Route :=
  Cost.bind (Cost.add s w) fun y =>
  Cost.bind (Cost.le y t) fun ok =>
  Cost.bind (Cost.div w 2) fun half =>
  Cost.bind (Cost.sub bits i) fun j =>
  Cost.bind (address bits y j) fun a =>
  branch (ret ok) (fun _ => ret (true,y,half,a)) (fun _ => ret (false,s,half,a))

def reverse (bits i s w : ℕ) : Run Route :=
  Cost.bind (Cost.mul w 2) fun double =>
  Cost.bind (Cost.mod s double) fun bit =>
  Cost.bind (Cost.eq bit 0) fun even =>
  Cost.bind (Cost.sub s w) fun y =>
  Cost.bind (address bits s i) fun a =>
  branch (ret even) (fun _ => ret (false,s,double,a)) (fun _ => ret (true,y,double,a))

def route (q : Request) (i : ℕ) (z : State) : Run Route :=
  branch (ret q.2.2) (fun _ => reverse q.1 i z.1 z.2.1)
    (fun _ => forward q.1 q.2.1 i z.1 z.2.1)

def readStep (a : Store) (q : Request) (x : ℕ) (p : Route) :=
  branch (ret p.1) (fun _ => cross a p.2.2.2 q.1 q.2.2 x) (fun _ => ret x)

def tick (q : Request) (a : Store) (i : ℕ) (z : State) : Run State :=
  Cost.bind (route q i z) fun p =>
  Cost.bind (readStep a q z.2.2 p) fun x =>
  ret (p.2.1,p.2.2.1,x)

def start (q : Request) (w x : ℕ) : Run State :=
  branch (ret q.2.2) (fun _ => ret (q.2.1,1,x)) (fun _ => ret (0,w,x))

def doubled (bits : ℕ) := loop bits (fun _ i => Cost.mul i 2) 1

def travelTo (a : Store) (q : Request) (x : ℕ) :=
  Cost.bind (Cost.add q.1 1) fun n =>
  Cost.bind (doubled q.1) fun width =>
  Cost.bind (start q width x) fun z =>
  Cost.bind (loop n (tick q a) z) fun y => ret y.2.2

theorem doubled_eq (bits : ℕ) : doubled bits = (2^bits,1+3*bits) := by
  unfold doubled
  induction bits with
  | zero => rfl
  | succ bits ih =>
    rw [loop_succ,ih,pow_succ]
    exact Prod.ext rfl (by simp [Cost.mul]; omega)

theorem forward_eq (bits t i s w : ℕ) :
    forward bits t i s w =
      ((decide (s+w ≤ t),if s+w ≤ t then s+w else s,w/2,slot bits (s+w) (bits-i)),17) := by
  by_cases go : s+w ≤ t <;>
    simp [forward,Cost.bind,Cost.add,Cost.le,Cost.div,Cost.sub,address_eq,branch,ret,go]

theorem reverse_eq (bits i s w : ℕ) :
    reverse bits i s w =
      ((decide (¬ w*2 ∣ s),if w*2 ∣ s then s else s-w,w*2,slot bits s i),17) := by
  by_cases go : w*2 ∣ s <;> simp only [Nat.dvd_iff_mod_eq_zero] at go ⊢ <;>
    simp [reverse,Cost.bind,Cost.mul,Cost.mod,Cost.eq,Cost.sub,address_eq,branch,ret,go]

theorem going (bits t i s w x : ℕ) (a : Store) (ok : s+w ≤ t) :
    let z := cross a (slot bits (s+w) (bits-i)) bits false x
    tick (bits,t,false) a i (s,w,x) = ((s+w,w/2,z.1),z.2+21) := by
  simp only [tick,Cost.bind,route,branch,ret,Bool.false_eq_true,ite_false,forward_eq,ite_eq_left ok,
    readStep,decide_eq_true ok,ite_true]
  exact Prod.ext rfl (by dsimp; omega)

theorem staying (bits t i s w x : ℕ) (a : Store) (no : ¬ s+w ≤ t) :
    tick (bits,t,false) a i (s,w,x) = ((s,w/2,x),21) := by
  simp only [tick,Cost.bind,route,branch,ret,Bool.false_eq_true,ite_false,forward_eq,ite_eq_right no,
    readStep,decide_eq_false no]

theorem returning (bits t i s w x : ℕ) (a : Store) (go : ¬ w*2 ∣ s) :
    let z := cross a (slot bits s i) bits true x
    tick (bits,t,true) a i (s,w,x) = ((s-w,w*2,z.1),z.2+21) := by
  simp only [tick,Cost.bind,route,branch,ret,ite_true,reverse_eq,ite_eq_right go,
    readStep,decide_eq_true go]
  exact Prod.ext rfl (by dsimp; omega)

theorem waiting (bits t i s w x : ℕ) (a : Store) (no : w*2 ∣ s) :
    tick (bits,t,true) a i (s,w,x) = ((s,w*2,x),21) := by
  simp [tick,Cost.bind,route,branch,ret,reverse_eq,no,readStep]

end GMP.Tour.History
