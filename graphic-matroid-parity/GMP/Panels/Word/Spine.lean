import GMP.Structures.Auto

/-!
# Iterative implementation of a descent and its return

An explicit array stores one scalar frame per descent. An independent
ascending loop reads the frames in reverse. The recursive specification
keeps the owned state and the measured costs of the three user routines.
The two loops, stack allocation and scalar frame operations cost exactly
fifteen units per level and six more per call.
-/

namespace GMP.Panels.Spine

open GMP.Cost

variable {X Y R : Type} {F : Type} [Field F] [DecidableEq F]
  (d : Y) (down : X → Run (X × Y)) (bottom : X → Run R) (up : Y × R → Run R)


abbrev State (Y X : Type) := (ℕ × Array Y) × X

def push (z : State Y X) : Run (State Y X) :=
  Cost.bind (Cost.frame down z) fun e =>
  let a := Cost.frame Cost.appendCell ((e.1.1,e.2.1),e.1.2,e.2.2)
  (((a.1.1.1,a.1.2),a.1.1.2),a.2)

def pop (i : ℕ) (z : State Y R) : Run (State Y R) :=
  Cost.bind (Cost.size z.1.2) fun n =>
  Cost.bind (Cost.add i 1) fun depth =>
  Cost.bind (Cost.sub n depth) fun k =>
  Cost.bind (Cost.read z.1.2 k d) fun y =>
  Cost.frame up (z.1,y,z.2)

def trip (n : ℕ) (z : State Y X) : Run (State Y R) :=
  Cost.bind (Cost.loop n (fun _ => push down) z) fun a =>
  Cost.bind (Cost.frame bottom a) fun b =>
  Cost.loop n (pop d up) b

def apply (z : ℕ × X) : Run R :=
  Cost.bind (Cost.extend z 0 d) fun a =>
  let out := trip d down bottom up z.1 ((a.1.1,a.2),a.1.2)
  (out.1.2,out.2)

def recursor : ℕ → X → Run R
  | 0,x => bottom x
  | k+1,x =>
    Cost.bind (down x) fun a =>
    Cost.bind (recursor k a.1) fun r => up (a.2,r)

theorem push_eq (b : ℕ) (a : Array Y) (x : X) :
    push down ((b,a),x) = (((b,a.push (down x).1.2),(down x).1.1),(down x).2+5) := by
  simp only [push,Cost.frame,Cost.bind,Cost.appendCell]

theorem pop_eq (b i : ℕ) (a : Array Y) (r : R) :
    pop d up i ((b,a),r) =
      let z := up (a[a.size-(i+1)]?.getD d,r)
      (((b,a),z.1),z.2+8) := by
  simp only [pop,Cost.frame,Cost.bind,Cost.size,Cost.add,Cost.sub,Cost.read]
  exact Prod.ext rfl (by dsimp only; omega)

end GMP.Panels.Spine

namespace GMP.Panels.Spine

open GMP.Cost

variable {X Y R : Type} {F : Type} [Field F] [DecidableEq F]
  (d : Y) (down : X → Run (X × Y)) (bottom : X → Run R) (up : Y × R → Run R)


private theorem no_offset (f : X → Run X) (n i : ℕ) (x : X) :
    Cost.loopFrom (fun _ => f) n i x = Cost.loop n (fun _ => f) x := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [Cost.loop,Cost.loopFrom,Cost.loopFrom]
    simp only [ih]

theorem loop_front (f : X → Run X) (n : ℕ) (x : X) :
    Cost.loop (n+1) (fun _ => f) x =
      let a := f x
      let z := Cost.loop n (fun _ => f) a.1
      (z.1,a.2+2+z.2) := by
  rw [Cost.loop,Cost.loopFrom]
  simp only [no_offset]

theorem trip_next (n : ℕ) (a : Array Y) (x : X) (b : ℕ) :
    trip d down bottom up (n+1) ((b,a),x) =
      let v := push down ((b,a),x)
      let mid := trip d down bottom up n v.1
      let out := pop d up n mid.1
      (out.1,v.2 + mid.2 + out.2 + 4) := by
  simp only [trip,loop_front,Cost.bind,Cost.loop_succ (pop d up)]
  exact Prod.ext rfl (by dsimp only; omega)

theorem saved (n : ℕ) (z : State Y X) :
    (Cost.loop n (fun _ => push down) z).1.1.1 = z.1.1 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [loop_front]
    exact (ih _).trans rfl

end GMP.Panels.Spine

namespace GMP.Panels.Spine

open GMP.Cost

variable {X Y R : Type} {F : Type} [Field F] [DecidableEq F]
  (d : Y) (down : X → Run (X × Y)) (bottom : X → Run R) (up : Y × R → Run R)


theorem stacked (n : ℕ) (a : Array Y) (x : X) (b : ℕ) :
    ∃ p : Array Y, p.size = a.size + n ∧ (∀ i < a.size, p[i]? = a[i]?) ∧
      trip d down bottom up n ((b,a),x) =
        (((b,p),(recursor down bottom up n x).1),(recursor down bottom up n x).2+15*n+4) := by
  induction n generalizing a x with
  | zero =>
    refine ⟨a,rfl,fun _ _ => rfl,?_⟩
    simp only [trip,Cost.loop_zero,Cost.bind,Cost.frame,recursor]
    exact Prod.ext rfl (by dsimp only; omega)
  | succ n ih =>
    obtain ⟨p,sz,pre,eq⟩ := ih (a.push (down x).1.2) (down x).1.1
    rw [Array.size_push] at sz
    have last : p[p.size-(n+1)]?.getD d = (down x).1.2 := by
      rw [show p.size-(n+1) = a.size by omega,pre _ (by simp)]
      simp
    refine ⟨p,by omega,?_,?_⟩
    · intro i hi
      rw [pre _ (by simp; omega),Array.getElem?_push,ite_eq_right (Nat.ne_of_lt hi)]
    rw [trip_next,push_eq]
    simp only [eq,pop_eq,last,recursor,Cost.bind]
    exact Prod.ext rfl (by dsimp only; omega)

theorem apply_eq (n : ℕ) (x : X) :
    apply d down bottom up (n,x) =
      ((recursor down bottom up n x).1,(recursor down bottom up n x).2+15*n+6) := by
  obtain ⟨_,_,_,e⟩ := stacked d down bottom up n (Array.replicate 0 d) x n
  simp only [apply,Cost.bind,Cost.extend,Cost.alloc,e]
  exact Prod.ext rfl (by dsimp only; omega)

end GMP.Panels.Spine

namespace GMP.Panels.Spine

open GMP.Cost

variable {X Y R : Type} {F : Type} [Field F] [DecidableEq F]
  (d : Y) (down : X → Run (X × Y)) (bottom : X → Run R) (up : Y × R → Run R)


theorem check_push (scalar : Scalar F Y) (a : Checked F down) :
    Checked F (push down) := by
  have mv : Move F (fun z : (ℕ × Array Y) × X × Y =>
      ((z.1.1,z.2.1),z.1.2,z.2.2)) := by certify_cost
  have ins := Checked.input mv (Checked.frame (Checked.appendCell (.scalar scalar)))
  have sw : Move F (fun z : (ℕ × X) × Array Y => ((z.1.1,z.2),z.1.2)) := by certify_cost
  exact .pipe (.frame a) (.output ins sw)

theorem check_pop (scalar : Scalar F Y) (a : Checked F up) :
    Checked F (fun z : ℕ × State Y R => pop d up z.1 z.2) := by
  unfold pop
  certify_cost [a]

theorem check_trip (scalar : Scalar F Y)
    (a : Checked F down) (b : Checked F bottom) (c : Checked F up) :
    Checked F (fun z : State Y X => trip d down bottom up z.1.1 z) := by
  have dive := Checked.loop (n := fun x : State Y X => x.1.1) (.fst (.fst .arg))
    (Checked.input (Move.snd (X := ℕ)) (check_push down scalar a))
  have rise := Checked.loop (n := fun x : State Y R => x.1.1) (.fst (.fst .arg))
    (check_pop d up scalar c)
  have out := Checked.pipe dive (Checked.pipe (Checked.frame b) rise)
  have eq : (fun z : State Y X => trip d down bottom up z.1.1 z) =
      (fun z => Cost.bind (Cost.loop z.1.1 (fun _ => push down) z) fun x =>
        Cost.bind (Cost.frame bottom x) fun y => Cost.loop y.1.1 (pop d up) y) := by
    funext z
    simp only [trip,Cost.bind,Cost.frame,saved]
  rw [eq]
  exact out

theorem checked (scalar : Scalar F Y)
    (a : Checked F down) (b : Checked F bottom) (c : Checked F up) :
    Checked F (apply d down bottom up) := by
  have mv : Move F (fun z : (ℕ × X) × Array Y => ((z.1.1,z.2),z.1.2)) := by certify_cost
  exact Checked.pipe (.extend scalar (.lit .index 0) (.lit scalar d))
    (.output (.input mv (check_trip d down bottom up scalar a b c)) .snd)

end GMP.Panels.Spine
