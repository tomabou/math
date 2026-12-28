import GMP.Structures.Generate
import GMP.Panels.Thick.Measurements

/-!
# Iteration and concatenation with uneven work per call

Charges are summed over the calls actually made. Extending the output
costs one read and one append per returned scalar record, plus loop
bookkeeping.
-/

namespace GMP.Panels.Thick.Stream

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}


/-! Iteration with a separately charged cost for every slot. -/

theorem bound {init : X} {body : ℕ → X → Run X} (P : ℕ → X → Prop)
    (fee : ℕ → ℕ) (start : P 0 init)
    (step : ∀ i < n, ∀ x, P i x → P (i+1) (body i x).1 ∧ (body i x).2 ≤ fee i) :
    P n (Cost.loop n body init).1 ∧
      (Cost.loop n body init).2 ≤ 1 + 2*n + ∑ i ∈ range n, fee i := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    obtain ⟨ok,pay⟩ := ih (fun i hi => step i (by omega))
    obtain ⟨next,price⟩ := step n (by omega) _ ok
    rw [loop_succ,sum_range_succ]
    exact ⟨next,by dsimp only; omega⟩

variable {p : Generator E A} {g : ℕ → A}

theorem generated (b : A)
    (restored : ∀ i < n, (p (e,i)).1 = (e,g i)) :
    let z := fill p b (n,e)
    z.1.1 = e ∧ Reads z.1.2 n g ∧
      z.2 ≤ 3 + 7*n + ∑ i ∈ range n, (p (e,i)).2 := by
  let P := fun i (s : GMP.Structures.Generation.State E A) =>
    s.1 = (n,e) ∧ s.2.size = n ∧ ∀ j < i, s.2[j]? = some (g j)
  have init : P 0 ((n,e),Array.replicate n b) := by simp [P]
  have step (i) (hi : i < n) (s : GMP.Structures.Generation.State E A) (old : P i s) :
      P (i+1) (writeAt p i s).1 ∧ (writeAt p i s).2 ≤ (p (e,i)).2+2 := by
    simp only [writeAt,Cost.bind,frame,Cost.edit,Cost.write,old.1,restored i hi]
    refine ⟨⟨rfl,by simp [old.2.1],?_⟩,by omega⟩
    intro j hj
    dsimp only
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
    · simpa [ne_of_gt h] using old.2.2 j h
    simp [old.2.1,hi]
  obtain ⟨ok,tm⟩ := bound (body := writeAt p) (n := n) P (fun i => (p (e,i)).2+2) init step
  refine ⟨congrArg Prod.snd ok.1,ok.2,?_⟩
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at tm
  simp only [fill,Cost.bind,extend,alloc]
  omega

end GMP.Panels.Thick.Stream

namespace GMP.Panels.Thick.Stream

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}


abbrev Chunk (E A : Type) := Generator E (Array A)

def transfer (a : A) (i : ℕ) (z : Array A × Array A) : Run (Array A × Array A) :=
  Cost.bind (Cost.read z.1 i a) fun v => frame appendCell (z.1,z.2,v)

def combine (a : A) (z : Array A × Array A) : Run (Array A) :=
  Cost.bind (Cost.size z.1) fun n =>
  let r := Cost.loop n (transfer a) z
  (r.1.2,r.2)

def pour (p : Chunk E A) (a : A) (i : ℕ) (z : E × Array A) : Run (E × Array A) :=
  Cost.bind (frame p (z.2,z.1,i)) fun v => frame (combine a) (v.2.1,v.2.2,v.1)

def gather (p : Chunk E A) (a : A) (z : ℕ × E) : Run (E × Array A) :=
  Cost.bind (frame newArray (z,())) fun v => Cost.loop v.1.1 (pour p a) (v.1.2,v.2)

theorem transfer_checked (p : Scalar Bit A) (a : A) :
    Checked Bit (fun z : ℕ × Array A × Array A => transfer a z.1 z.2) := by
  certify_cost [Checked.appendCell (F := Bit) (.scalar p)]

theorem combine_checked (p : Scalar Bit A) (a : A) : Checked Bit (combine a) := by
  let step (i : ℕ) (_ : ℕ) (z : Array A × Array A) := transfer a i z
  have chk : Checked Bit (fun z : ℕ × ℕ × Array A × Array A =>
      keep z.2.1 (step z.1 z.2.1 z.2.2)) := by
    let mv : Move Bit (fun z : ℕ × ℕ × Array A × Array A =>
        (z.2.1,z.1,z.2.2)) := by certify_cost
    exact Checked.input mv (.frame (transfer_checked p a))
  have go := checkedLoop (n := id) (body := step) .arg chk
  exact Checked.bind (.size (.fst .arg)) (.input .swap (.output go (.comp .snd .snd)))

theorem pour_checked (u : Scalar Bit A) (a : A) {p : Chunk E A} (prog : Checked Bit p) :
    Checked Bit (fun z : ℕ × E × Array A => pour p a z.1 z.2) := by
  certify_cost [combine_checked u a]

theorem gather_checked (u : Scalar Bit A) (a : A) {p : Chunk E A} (prog : Checked Bit p) :
    Checked Bit (gather p a) := by
  have fresh : Checked Bit (fun z : ℕ × E => keep z (newArray (Y := A) ())) :=
    .input (.save .unit (.lit .unit ())) (.frame (.newArray (.scalar u)))
  let step (i : ℕ) (_ : ℕ) (z : E × Array A) := pour p a i z
  have chk : Checked Bit (fun z : ℕ × ℕ × E × Array A =>
      keep z.2.1 (step z.1 z.2.1 z.2.2)) := by
    let mv : Move Bit (fun z : ℕ × ℕ × E × Array A =>
        (z.2.1,z.1,z.2.2)) := by certify_cost
    exact Checked.input mv (.frame (pour_checked u a prog))
  have go := checkedLoop (n := id) (body := step) .arg chk
  exact Checked.pipe fresh (.input .assoc (.output go .snd))

theorem combine_spec (a : A) (x y : Array A) :
    (combine a (x,y)).1.toList = y.toList ++ x.toList ∧
      (combine a (x,y)).2 ≤ 3 + 10*x.size := by
  let P (i : ℕ) (z : Array A × Array A) :=
    z.1 = x ∧ z.2.toList = y.toList ++ x.toList.take i
  have start : P 0 (x,y) := by simp [P]
  have next (i) (hi : i < x.size) (z : Array A × Array A) (old : P i z) :
      P (i+1) (transfer a i z).1 ∧ (transfer a i z).2 ≤ 8 := by
    obtain ⟨l,r⟩ := old
    simp only [P,transfer,Cost.bind,Cost.read,frame,appendCell,l,r,Array.toList_push,
      List.take_add_one,Array.getElem?_toList,Array.getElem?_eq_getElem hi]
    simp
  obtain ⟨ok,price⟩ := loop_bound P start next
  simp only [combine,Cost.bind,Cost.size]
  have trim : x.toList.take x.size = x.toList := List.take_of_length_le (by simp)
  exact ⟨by rw [ok.2,trim],by omega⟩

end GMP.Panels.Thick.Stream

namespace GMP.Panels.Thick.Stream

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}


variable {p : Chunk E A} {f : ℕ → Array A}

def joined (f : ℕ → Array A) (n : ℕ) :=
  (List.range n).flatMap (fun i => (f i).toList)

theorem joined_members {x : A} : x ∈ joined f n ↔ ∃ i < n, x ∈ (f i).toList := by
  simp [joined]

theorem joined_length (f : ℕ → Array A) (n : ℕ) :
    (joined f n).length = ∑ i ∈ range n, (f i).size := by
  induction n with
  | zero => simp [joined]
  | succ n ih =>
    rw [sum_range_succ,← ih]
    simp [joined,List.range_succ]

theorem gathered (a : A) (back : ∀ i < n, (p (e,i)).1 = (e,f i)) :
    let z := gather p a (n,e)
    z.1.1 = e ∧ z.1.2.toList = joined f n ∧
      z.2 ≤ 5 + 6*n + ∑ i ∈ range n, ((p (e,i)).2 + 10*(f i).size) := by
  let P i (z : E × Array A) := z.1 = e ∧ z.2.toList = joined f i
  let fee i := (p (e,i)).2 + 10*(f i).size + 4
  have initial : P 0 (e,#[]) := by simp [P,joined]
  have next (i) (hi : i < n) (z : E × Array A) (ok : P i z) :
      P (i+1) (pour p a i z).1 ∧ (pour p a i z).2 ≤ fee i := by
    obtain ⟨w,tm⟩ := combine_spec a (f i) z.2
    simp only [P,pour,Cost.bind,frame,ok.1,back i hi,w,ok.2,true_and]
    exact ⟨by simp [joined,List.range_succ],by unfold fee; omega⟩
  obtain ⟨u,v⟩ := bound (body := pour p a) (n := n) P fee initial next
  refine ⟨u.1,u.2,?_⟩
  unfold fee at v
  simp only [sum_add_distrib,sum_const,card_range,smul_eq_mul] at v
  simp only [gather,Cost.bind,frame,newArray,sum_add_distrib]
  omega

theorem sum_bound {u v : ℕ → ℕ} {m n : ℕ}
    (point : ∀ i < n, u i ≤ m * (v i+1)) :
    (∑ i ∈ range n, u i) ≤ m * ((∑ i ∈ range n, v i) + n) := by
  apply le_trans (sum_le_sum (fun i hi => point i (mem_range.mp hi)))
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,smul_eq_mul,Nat.mul_one]

theorem sum_pointwise {m n : ℕ} {u : ℕ → ℕ} (point : ∀ i < n, u i ≤ m) :
    (∑ i ∈ range n, u i) ≤ m*n := by
  exact (sum_le_sum (fun i hi => point i (mem_range.mp hi))).trans_eq
    (by rw [sum_const,card_range,smul_eq_mul,Nat.mul_comm])

end GMP.Panels.Thick.Stream

namespace GMP.Panels.Thick.Stream

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

open GMP.Structures.Generation
variable {A E : Type} {a : A} {e : E} {q r : ℕ}


def tabulate (n : ℕ) (f : ℕ → A) := Array.ofFn (fun i : Fin n => f i.val)

theorem table_value {f : ℕ → A} {v : Array A} (ok : Micro.Table n f v) : v = tabulate n f := by
  refine Array.ext (by simp [tabulate,ok.size]) ?_
  intro i hi hj
  have l : i < n := hi.trans_eq ok.size
  have read := ok.cell i l
  rw [Array.getElem?_eq_getElem hi] at read
  exact (Option.some.inj read).trans (by simp [tabulate])

@[simp] theorem size_tabulate (n : ℕ) (f : ℕ → A) : (tabulate n f).size = n := by
  simp [tabulate]

theorem cell_tabulate (f : ℕ → A) (hi : i < n) : (tabulate n f)[i]? = some (f i) := by
  rw [Array.getElem?_eq_getElem (by rw [size_tabulate]; exact hi)]
  simp [tabulate]

theorem cells {f : ℕ → A} (v : Array A) :
    v = tabulate n f ↔ Reads v n f := by
  refine ⟨fun e => e.symm ▸ ?_,fun h => table_value ⟨h.1,h.2⟩⟩
  exact ⟨size_tabulate _ _,fun _ => cell_tabulate _⟩

variable {w n : X → ℕ} {f : X × ℕ → A}

def enumerate (s : Scalar Bit A) (d : A) (num : Code w n)
    (v : Code (fun z : X × ℕ => w z.1) f) :
    Linear w n (fun x => tabulate (n x) (fun i => f (x,i))) where
  run := Micro.enumerate d num v
  checked := Micro.checkedEnumerate s d num v
  value := by
    obtain ⟨c,e,h⟩ := Micro.enumerate_spec d num v
    exact fun x => table_value (h x).1
  time := by
    obtain ⟨c,e,h⟩ := Micro.enumerate_spec d num v
    exact ⟨fun x => c*(w x+1)^e,⟨c,e,fun _ => le_rfl⟩,fun x => (h x).2⟩

end GMP.Panels.Thick.Stream
