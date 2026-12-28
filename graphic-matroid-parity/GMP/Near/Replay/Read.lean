import GMP.Near.Replay.Template

/-!
# Six addresses for an individual face

An exception address is zero for padding, or one plus a pivot
slot. Two equal exceptional terms cancel, as do two equal ranks.
-/

namespace GMP.Near.Replay

open GMP.Queries.Digit
open GMP.Reduction.ArrayCode (load)
open GMP.Near.Fixed

abbrev Pair := ℕ × ℕ
abbrev Letters := Radix.Key × Pair

def fits (d : Sheet) (e : Pair) := e.1 ≤ 2*d.1 ∧ e.2 ≤ 2*d.1
def adjust (e : Pair) (j : ℕ) := unit e.1 j + unit e.2 j

def letters (t : ℕ) (r : Radix.Key) (e : Pair) : Letters :=
  ((base t+r.1,base t+r.2.1,base t+r.2.2.1,base t+r.2.2.2),2*t+e.1,2*t+e.2)

def lettersCode : Formula Bit (fun z : ℕ × Radix.Key × Pair => letters z.1 z.2.1 z.2.2) := by
  fixed_formula

def indices (u : Letters) :=
  [u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2,u.2.1,u.2.2]

def Range (t i : ℕ) := 2*t ≤ i ∧ i < span t
def Inside (t : ℕ) (u : Letters) := ∀ i ∈ indices u, Range t i

variable {d : Sheet} {i j k x y : ℕ} {a : Index}
  {r v : Radix.Key} {e : Pair} {p q : Letters}

theorem inside (h : Order.Located a (width d) r v) (u : fits d e) :
    Inside d.1 (letters d.1 v e) := by
  have m := h.1.length
  have n := h.2.1.length
  have l := h.2.2.1.length
  have s := h.2.2.2.length
  simp only [Inside,Range,indices,letters,base,span,List.mem_cons,List.not_mem_nil,or_false]
  unfold width at m n l s
  unfold fits at u
  intro z hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem clear (a : Index) (one : Inside d.1 p) (two : Inside d.1 q) :
    eval (matrix d a) (indices p) (indices q) = 0 := by
  have zero (x) (hx : x ∈ indices p) : line (matrix d a) x (indices q) = 0 := by
    unfold line
    apply List.sum_eq_zero
    intro u hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    rw [matrix,ite_eq_right (not_lt_of_ge (one x hx).1),
      ite_eq_right (not_lt_of_ge (two y hy).1)]
  unfold eval
  apply List.sum_eq_zero
  intro u hu
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  exact zero x hx

theorem singleton_upper (a : Index) (hi : i ≤ 2*d.1) (hj : j < 2*d.1) :
    matrix d a (2*d.1+i) j = unit i j := by
  rw [matrix,ite_eq_right (by omega : ¬2*d.1+i < 2*d.1),ite_eq_left hj,
    component,ite_eq_left (by unfold base; omega),Nat.add_sub_cancel_left]

theorem singleton_lower (a : Index) (hi : i < 2*d.1) (hj : j ≤ 2*d.1) :
    matrix d a i (2*d.1+j) = unit j i := by
  rw [matrix,ite_eq_left hi,ite_eq_right (by omega : ¬2*d.1+j < 2*d.1),
    component,ite_eq_left (by unfold base; omega),Nat.add_sub_cancel_left]

theorem interval_upper (s : Sorted d a) (hj : j < 2*d.1)
    (h : Cascade.Prefix (load a) (width d) x y) :
    matrix d a (base d.1+y) j = single (false,bot d j,x) := by
  have huge : 2*d.1 ≤ base d.1 := by unfold base; omega
  rw [matrix,ite_eq_right (by omega : ¬base d.1+y < 2*d.1),ite_eq_left hj,
    component,ite_eq_right (by omega : ¬base d.1+y < base d.1),Nat.add_sub_cancel_left]
  exact upper_same (Order.mimic s h) hj

theorem interval_lower (s : Sorted d a) (hi : i < 2*d.1)
    (h : Cascade.Prefix (load a) (width d) x y) :
    matrix d a i (base d.1+y) = single (true,top d i,x) := by
  have huge : 2*d.1 ≤ base d.1 := by unfold base; omega
  rw [matrix,ite_eq_left hi,ite_eq_right (by omega : ¬base d.1+y < 2*d.1),
    component,ite_eq_right (by omega : ¬base d.1+y < base d.1),Nat.add_sub_cancel_left]
  exact lower_same (Order.mimic s h) hi

end GMP.Near.Replay

/-! # Profile semantics of the six addresses -/

namespace GMP.Near.Replay

open GMP.Queries.Digit

variable {d : Sheet} {i j : ℕ} {a : Index}
  {r v : Radix.Key} {e : Pair} {p q : Letters}

theorem eval_upper (s : Sorted d a) (hj : j < 2*d.1)
    (h : Order.Located a (width d) r v) (u : fits d e) :
    eval (matrix d a) (indices (letters d.1 v e)) [j] = raw r (bot d j) + adjust e j := by
  rw [← sum_upper]
  simp only [eval,line,indices,letters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,interval_upper s hj h.1,interval_upper s hj h.2.1,interval_upper s hj h.2.2.1,
    interval_upper s hj h.2.2.2,singleton_upper a u.1 hj,singleton_upper a u.2 hj,
    Short.four,adjust]
  abel

theorem eval_lower (s : Sorted d a) (hi : i < 2*d.1)
    (h : Order.Located a (width d) r v) (u : fits d e) :
    eval (matrix d a) [i] (indices (letters d.1 v e)) = raw (top d i) r + adjust e i := by
  rw [← sum_lower]
  simp only [eval,line,indices,letters,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,interval_lower s hi h.1,interval_lower s hi h.2.1,interval_lower s hi h.2.2.1,
    interval_lower s hi h.2.2.2,singleton_lower a hi u.1,singleton_lower a hi u.2,
    Short.four,adjust]
  abel

variable {J : Type} {h : Path J} {x y : J} {z : Radix.Key} {g : Pair}

def Captured (h : Path J) (d : Sheet) :=
  ∀ i < d.1, ∀ β, ∀ j < d.1, ∀ γ,
    pivot d (slot i β) (slot j γ) = h.value 0 (h.top i β) (h.bottom j γ)

structure First (h : Path J) (d : Sheet) (x : J) (r : Radix.Key) (e : Pair) : Prop where
  ok : fits d e
  hit : ∀ j < d.1, ∀ β, raw r (bot d (slot j β)) + adjust e (slot j β) =
    h.value 0 x (h.bottom j β)

structure Last (h : Path J) (d : Sheet) (y : J) (z : Radix.Key) (g : Pair) : Prop where
  ok : fits d g
  hit : ∀ i < d.1, ∀ β, raw (top d (slot i β)) z + adjust g (slot i β) =
    h.value 0 (h.top i β) y

def Encoded (d : Sheet) (a : Index) (r : Radix.Key) (e : Pair) (p : Letters) :=
  ∃ v, Order.Located a (width d) r v ∧ p = letters d.1 v e

theorem Encoded.inside (c : Encoded d a r e p) (ok : fits d e) : Inside d.1 p := by
  obtain ⟨v,l,rfl⟩ := c
  exact Replay.inside l ok

theorem slot_lt {t : ℕ} (hi : i < t) (β : Fin 2) : slot i β < 2*t := by
  unfold slot
  omega

theorem Captured.init (u : Captured h d) (a : Index) : Initial h d.1 (matrix d a) := by
  intro i hi β j hj γ
  rw [matrix,ite_eq_left (slot_lt hi β),ite_eq_left (slot_lt hj γ),u i hi β j hj γ]

theorem First.upper (u : First h d x r e) (s : Sorted d a) (c : Encoded d a r e p) :
    Upper h d.1 (matrix d a) x (indices p) := by
  obtain ⟨v,l,rfl⟩ := c
  intro j hj β
  rw [eval_upper s (slot_lt hj β) l u.ok,u.hit j hj β]

theorem Last.lower (u : Last h d y z g) (s : Sorted d a) (c : Encoded d a z g q) :
    Lower h d.1 (matrix d a) y (indices q) := by
  obtain ⟨v,l,rfl⟩ := c
  intro i hi β
  rw [eval_lower s (slot_lt hi β) l u.ok,u.hit i hi β]

theorem Captured.correct (u : Captured h d) (s : Sorted d a) (w : Walk h d.1)
    (on : h.upper d.1 x) (live : h.lower d.1 y)
    (f : First h d x r e) (l : Last h d y z g)
    (one : Encoded d a r e p) (two : Encoded d a z g q) :
    h.value d.1 x y = h.value 0 x y +
      eval (replay (matrix d a) d.1) (indices p) (indices q) :=
  answer w (u.init a) on (f.upper s one) live (l.lower s two)
    (clear a (one.inside f.ok) (two.inside l.ok))

end GMP.Near.Replay

/-! # Thirty-six scalar reads per correction, including repetitions -/

namespace GMP.Near.Replay

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

def sumLine (z : Box × ℕ × Letters) :=
  let k := z.2.2
  let a := cell (z.1,z.2.1,k.1.1)
  let b := cell (z.1,z.2.1,k.1.2.1)
  let c := cell (z.1,z.2.1,k.1.2.2.1)
  let d := cell (z.1,z.2.1,k.1.2.2.2)
  let e := cell (z.1,z.2.1,k.2.1)
  let f := cell (z.1,z.2.1,k.2.2)
  plus (a,plus (b,plus (c,plus (d,plus (e,plus (f,0))))))

def total (z : Box × Letters × Letters) :=
  let k := z.2.1
  let a := sumLine (z.1,k.1.1,z.2.2)
  let b := sumLine (z.1,k.1.2.1,z.2.2)
  let c := sumLine (z.1,k.1.2.2.1,z.2.2)
  let d := sumLine (z.1,k.1.2.2.2,z.2.2)
  let e := sumLine (z.1,k.2.1,z.2.2)
  let f := sumLine (z.1,k.2.2,z.2.2)
  plus (a,plus (b,plus (c,plus (d,plus (e,plus (f,0))))))

def sumCode : Formula Bit sumLine := by fixed_formula [cellCode,plusCode]
def totalCode : Formula Bit total := by fixed_formula [sumCode,plusCode]

theorem total_eq (n : ℕ) (a : Array Bit) (p q : Letters) :
    total ((n,a),p,q) = eval (squareOf n a) (indices p) (indices q) := rfl

variable {d : Sheet} {a : Index} {A : Grid} {t : ℕ} {u : Array Bit} {p q : Letters}

theorem Stores.total (h : Stores (span t) A u) (l : Inside t p) (r : Inside t q) :
    Replay.total ((span t,u),p,q) = eval A (indices p) (indices q) := by
  rw [total_eq,eval,eval]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [line,line]
  apply congrArg List.sum
  exact List.map_congr_left fun j hj => h i (l _ hi).2 j (r _ hj).2

variable {J : Type} {h : Path J} {x y : J} {z r : Radix.Key} {e g : Pair}

theorem Captured.total (v : Captured h d) (s : Sorted d a)
    (paid : Stores (span d.1) (replay (matrix d a) d.1) u)
    (w : Walk h d.1) (on : h.upper d.1 x) (live : h.lower d.1 y)
    (f : First h d x r e) (l : Last h d y z g)
    (one : Encoded d a r e p) (two : Encoded d a z g q) :
    h.value 0 x y + Replay.total ((span d.1,u),p,q) = h.value d.1 x y := by
  rw [paid.total (one.inside f.ok) (two.inside l.ok)]
  exact (v.correct s w on live f l one two).symm

end GMP.Near.Replay
