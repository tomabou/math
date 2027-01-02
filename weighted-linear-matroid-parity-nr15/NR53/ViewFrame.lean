import NR53.ViewKernel
import NR53.Loops
import NR53.ViewCert
import NR53.ViewCopy
import NR53.PendingAccess
import NR53.HeldFrame

/-! Finite entry expressions of linear cost in the current list width. -/
set_option autoImplicit false
namespace NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F]

namespace Scope
variable {S : Type}

section
variable {f : ℕ → X → Y} {g : ℕ → X → Z} {a b : ℕ → X → F}
  {d u : ℕ → X → ℕ} {h : ℕ → X → Bool} {m r : ℕ → X → ℤ}
  {v : ℕ → X → Mem Y}

def Wire (F : Type) [Field F] [DecidableEq F] (f : ℕ → X → Y) :=
  ∃ (p : Chip F X Y) (C : ℕ), ∀ w, p.eval w = f w ∧ p.charge w ≤ C*(w+1)

namespace Wire

theorem simple (p : Chip F X Y) (C : ℕ) (a : ∀ w x, p.eval w x = f w x)
    (h : ∀ w, p.charge w ≤ C) : Wire F f :=
  ⟨p,C,fun w => ⟨funext (a w),(h w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos w))⟩⟩

theorem var : Wire F (fun _ (x : X) => x) :=
  simple .var 0 (fun _ _ => rfl) (fun _ => le_rfl)

theorem seq {l : ℕ → Y → Z} (a : Wire F f) (b : Wire F l) :
    Wire F (fun w x => l w (f w x)) := by
  obtain ⟨p,C,g⟩ := a
  obtain ⟨q,D,h⟩ := b
  refine ⟨.seq p q,C+D,fun w => ⟨funext fun x => ?_,?_⟩⟩
  · simp only [Chip.eval,(g w).1,(h w).1]
  rw [add_mul];exact Nat.add_le_add (g w).2 (h w).2

theorem pair (a : Wire F f) (b : Wire F g) :
    Wire F (fun w x => (f w x,g w x)) := by
  obtain ⟨p,C,k⟩ := a
  obtain ⟨q,D,h⟩ := b
  refine ⟨.pair p q,C+D,fun w => ⟨funext fun x => ?_,?_⟩⟩
  · simp only [Chip.eval,(k w).1,(h w).1]
  rw [add_mul];exact Nat.add_le_add (k w).2 (h w).2

variable {j : ℕ → X → Y × Z}
theorem fst (d : Wire F j) : Wire F (fun w x => (j w x).1) :=
  d.seq (simple .left 0 (fun _ _ => rfl) (fun _ => le_rfl))

theorem snd (d : Wire F j) : Wire F (fun w x => (j w x).2) :=
  d.seq (simple .right 0 (fun _ _ => rfl) (fun _ => le_rfl))

theorem get (e : Wire F v) (l : Wire F d) :
    Wire F (fun w x => v w x (d w x)) :=
  (e.pair l).seq (simple .read 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem by_bool {g : ℕ → X → Y} (e : Wire F h) (l : Wire F f) (p : Wire F g) :
    Wire F (fun w x => if h w x then f w x else g w x) :=
  (e.pair (l.pair p)).seq (simple .pick 1 (fun _ _ => rfl) (fun _ => le_rfl))

end Wire

end

/-! An axis log is interpreted by a width-bounded loop. All unused terms select the field zero. The result agrees with the full incidence list under the physical list invariant. -/
section
open Finset Windows.Pending
variable {n m w i j : ℕ} {z : Board F} {d : Piece F}

abbrev Location (F : Type) := Piece F × ℕ × ℕ

def termAt (x : Location F) (t : ℕ) :=
  let a := names x.1 x.2.1
  if t < a.1 then x.1.2.2.1 x.2.1 (a.2 t) * x.1.2.2.2.1 (a.2 t) x.2.2 else 0

def portion (w : ℕ) (x : Location F) := Chip.linearSum (termAt x) w

def oneTerm (F : Type) [Field F] : Chip F (Location F × ℕ) F :=
  let a : Chip F (Location F × ℕ) (Piece F) := .seq .left .left
  let v := (a.seq .right).seq .right
  let b := v.seq .right
  let h : Chip F (Location F × ℕ) (ℕ × ℕ) := .seq .left .right
  let i := h.seq .left
  let j := h.seq .right
  let u := ((b.seq .right).pair i).seq .read
  let test := (Chip.right.pair (u.seq .left)).seq .less
  let k := ((u.seq .right).pair .right).seq .read
  let y := ((((v.seq .left).pair i).seq .read).pair k).seq .read
  let z := ((((b.seq .left).pair k).seq .read).pair j).seq .read
  (test.pair (((y.pair z).seq .product).pair (.lit 0))).seq .pick

theorem known_term (w : ℕ) (x : Location F) (i : ℕ) :
    (oneTerm F).eval w (x,i) = termAt x i := by
  simp only [Chip.eval,oneTerm,termAt,names]
  have e (P : Prop) [Decidable P] (a : F) :
      (if decide P then a else 0) = (if P then a else 0) := by simp
  exact e (i < (names x.1 x.2.1).1) _

theorem wire_portion : Wire F (portion (F:=F)) := by
  refine ⟨(oneTerm F).total,32,fun w => ⟨?_,?_⟩⟩
  · funext x
    simp only [Chip.eval,known_term,portion]
  · simp only [Chip.charge,oneTerm];omega

omit [DecidableEq F] in
theorem full_portion (h : (names d i).1 ≤ w) :
    portion w (d,i,j) = query d i j := by
  unfold portion query Repair.addF
  dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun t => d.2.2.1 i ((names d i).2 t) * d.2.2.2.1 ((names d i).2 t) j)]
  have p (k : ℕ) : Chip.linearSum (termAt (d,i,j)) k =
      ∑ t ∈ range k, termAt (d,i,j) t := by
    induction k with
    | zero => simp [Chip.linearSum]
    | succ k ih => rw [sum_range_succ,Chip.linearSum,ih]
  rw [p]
  refine Eq.trans (sum_subset (range_mono h) ?_).symm ?_
  · intro t _ u
    exact ite_eq_right (mt mem_range.mpr u)
  · exact sum_congr rfl (fun t y => ite_eq_left (mem_range.mp y))

end

/-! Scalar arithmetic and comparisons for virtual entries. -/
section
variable {f : ℕ → X → Y} {g : ℕ → X → Z} {a b : ℕ → X → F}
  {d u : ℕ → X → ℕ} {h : ℕ → X → Bool} {m r : ℕ → X → ℤ}
  {v : ℕ → X → Mem Y}
namespace Wire

theorem num (n : ℕ) : Wire F (fun _ (_ : X) => n) :=
  simple (.num n) 1 (fun _ _ => rfl) (fun _ => le_rfl)

theorem lit (c : F) : Wire F (fun _ (_ : X) => c) :=
  simple (.lit c) 1 (fun _ _ => rfl) (fun _ => le_rfl)

theorem int (n : ℤ) : Wire F (fun _ (_ : X) => n) :=
  simple (.int n) 1 (fun _ _ => rfl) (fun _ => le_rfl)

theorem add (e : Wire F a) (l : Wire F b) :
    Wire F (fun w x => a w x + b w x) :=
  (e.pair l).seq (simple .plus 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem mul (e : Wire F a) (l : Wire F b) :
    Wire F (fun w x => a w x * b w x) :=
  (e.pair l).seq (simple .product 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem plus (e : Wire F m) (l : Wire F r) :
    Wire F (fun w x => m w x + r w x) :=
  (e.pair l).seq (simple .sumInt 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem same (e : Wire F m) (l : Wire F r) :
    Wire F (fun w x => decide (m w x = r w x)) :=
  (e.pair l).seq (simple .sameInt 3 (fun _ _ => rfl) (fun _ => le_rfl))

theorem lt (e : Wire F d) (l : Wire F u) :
    Wire F (fun w x => decide (d w x < u w x)) :=
  (e.pair l).seq (simple .less 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem eq (e : Wire F d) (l : Wire F u) :
    Wire F (fun w x => decide (d w x = u w x)) :=
  (e.pair l).seq (simple .sameNat 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem inc (e : Wire F d) (l : Wire F u) :
    Wire F (fun w x => d w x + u w x) :=
  (e.pair l).seq (simple .inc 1 (fun _ _ => rfl) (fun _ => le_rfl))

theorem test {q : ℕ → X → Prop} [∀ w x, Decidable (q w x)] {g : ℕ → X → Y}
    (e : Wire F (fun w x => decide (q w x))) (l : Wire F f) (r : Wire F g) :
    Wire F (fun w x => if q w x then f w x else g w x) := by
  simpa only [decide_eq_true_eq] using e.by_bool l r

end Wire
end

/-! Both orientations of the two incidence forests are combined by scalar reads and additions. -/
section
open Finset Windows.Pending
variable {n m w i j : ℕ} {z : Board F} {d : Piece F}

def packed (w : ℕ) (d : Board F) : Grid F := fun i j =>
  d.1 i j + ((portion w (d.2.1.1,i,j) + portion w (d.2.1.2,i,j)) +
     (portion w (d.2.2.1,j,i) + portion w (d.2.2.2,j,i)))

theorem packed_eq (a : Access n m w z i j) : packed w z i j = Windows.Pending.read z i j := by
  unfold packed Windows.Pending.read waiting sumAt
  rw [full_portion (a.good.1.1.read_length a.short.1.1 a.row),
    full_portion (a.good.1.2.read_length a.short.1.2 a.row),
    full_portion (a.good.2.1.read_length a.short.2.1 a.col),
    full_portion (a.good.2.2.read_length a.short.2.2 a.col)]

theorem wire_packed {z : ℕ → X → Board F} {i j : ℕ → X → ℕ}
    (g : Wire F z) (a : Wire F i) (b : Wire F j) :
    Wire F (fun w x => packed w (z w x) (i w x) (j w x)) :=
  ((g.fst.get a).get b).add
    ((((g.snd.fst.fst.pair (a.pair b)).seq wire_portion).add
      ((g.snd.fst.snd.pair (a.pair b)).seq wire_portion)).add
    (((g.snd.snd.fst.pair (b.pair a)).seq wire_portion).add
      ((g.snd.snd.snd.pair (b.pair a)).seq wire_portion)))

end

/-! The two currently stored directions select four entries. A valid frame guarantees that the bounded row and column loops cover every required term. -/
section
open Held Windows.Pending
variable {n m w i j : ℕ} {z : Frame F}

def physical (w : ℕ) (z : Frame F) : Grid F :=
  express (packed w z.2.1) z.2.2.1 z.2.2.2

theorem physical_eq (h : Stored z w) (r : i < z.1.1) (s : j < z.1.2) :
    physical w z i j = Held.view z i j :=
  probe_congr (h.left _ r) (h.right _ s)
    (fun _ l _ t => packed_eq ⟨h.good,h.short,l,t⟩)

theorem wire_mix {a : ℕ → X → Ray F} {u v : ℕ → X → F}
    (d : Wire F a) (g : Wire F u) (l : Wire F v) :
    Wire F (fun w x => mix (a w x) (u w x) (v w x)) :=
  (d.snd.fst.mul g).add (d.snd.snd.mul l)

theorem wire_physical {z : ℕ → X → Frame F} {i j : ℕ → X → ℕ}
    (g : Wire F z) (a : Wire F i) (b : Wire F j) :
    Wire F (fun w x => physical w (z w x) (i w x) (j w x)) := by
  have l := g.snd.snd.fst.get a
  have r := g.snd.snd.snd.get b
  have t := g.snd.fst
  exact wire_mix l
    (wire_mix r (wire_packed t l.fst.fst r.fst.fst) (wire_packed t l.fst.fst r.fst.snd))
    (wire_mix r (wire_packed t l.fst.snd r.fst.fst) (wire_packed t l.fst.snd r.fst.snd))

end

end Scope

end NR53
