import GMP.Panels.Thick.Ascent
import GMP.Panels.Thick.Scatter

/-!
# Static range maxima in constant query time

The table is constructed in linear time in the total number of cells.
Lengths, logarithms and powers are stored in two auxiliary tapes.
-/

namespace GMP.Panels.Thick.Maxima

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {d p r u v : ℕ} {a t : Sparse}


def fill (f : ℕ → Sparse → ℕ) (n : ℕ) :=
  Micro.sweep (fun i s => put s i (f i s)) (blank n) n

theorem fill_spec {f : ℕ → Sparse → ℕ} (P : ℕ → ℕ → Prop)
    (step : ∀ i < n, ∀ s : Sparse, (∀ j < i, P j (s.value j)) → P i (f i s)) :
    ∀ i < n, P i ((fill f n).value i) := by
  refine (sweep_spec (g := fun i s => put s i (f i s)) (s := blank n) (n := n)
    (fun i s => s.size = n ∧ ∀ j < i, P j (s.value j))
    ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩ ?_).2
  intro i hi s st
  refine ⟨by rw [put_size,st.1],?_⟩
  intro j hj
  rw [put,Sparse.value_setAt (hi.trans_eq st.1.symm)]
  split
  next eq => subst j; exact step i hi s st.2
  exact st.2 j (by omega)

def raise (i : ℕ) (s : Sparse) := if i = 0 then 1 else 2*s.value (i-1)
def powers (h : ℕ) := fill raise (h+1)

theorem powers_eq (hi : i ≤ h) : (powers h).value i = 2^i := by
  refine fill_spec (f := raise) (fun i v => v = 2^i) ?_ i (Nat.lt_succ_of_le hi)
  rintro (_|j) _ s lower
  · rfl
  rw [raise,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,
    lower j (Nat.lt_succ_self _),pow_succ,Nat.mul_comm]

def follow (p : Sparse) (i : ℕ) (s : Sparse) :=
  let d := s.value (i-1)
  if i ≤ 1 then 0 else if 2*p.value d ≤ i then d+1 else d

def logs (p : Sparse) (n : ℕ) := fill (follow p) (n+1)

structure Covers (i d : ℕ) : Prop where
  left : 2^d ≤ i
  right : i < 2^(d+1)

theorem Covers.small (cover : Covers i d) (bound : i ≤ 2^h) : d ≤ h :=
  le_of_not_gt fun lt => (Nat.pow_lt_pow_right (by decide : 1 < 2) lt).not_ge
    (cover.left.trans bound)

theorem logs_ok (bound : n ≤ 2^h) (hi : i ≤ n) (pos : 0 < i) :
    Covers i ((logs (powers h) n).value i) := by
  refine fill_spec (f := follow (powers h)) (fun j d => 0 < j → Covers j d)
    ?_ i (Nat.lt_succ_of_le hi) pos
  intro j hj s lower jp
  unfold follow
  dsimp only
  split
  next le =>
    obtain rfl : j = 1 := by omega
    exact ⟨by decide,by decide⟩
  next gt =>
    have p := lower (j-1) (by omega) (by omega)
    rw [powers_eq (p.small (h := h) (by omega))]
    obtain ⟨l,r⟩ := p
    rw [pow_succ] at r
    split
    · constructor <;> simp only [pow_succ] <;> omega
    constructor
    · omega
    rw [pow_succ]; omega

end GMP.Panels.Thick.Maxima

namespace GMP.Panels.Thick.Maxima

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {d p r u v : ℕ} {a t : Sparse}


structure Major (a : Sparse) (i j v : ℕ) : Prop where
  some : ∃ p, i ≤ p ∧ p < j ∧ a.value p = v
  high : ∀ p, i ≤ p → p < j → a.value p ≤ v

theorem Major.one (a : Sparse) (i : ℕ) : Major a i (i+1) (a.value i) :=
  ⟨⟨i,le_rfl,by omega,rfl⟩,fun j l r => by rw [show j = i by omega]⟩

theorem Major.merge (u₀ : Major a i x u) (v₀ : Major a y j v)
    (l : i ≤ y) (r : x ≤ j) (b : y ≤ x) : Major a i j (max u v) := by
  constructor
  · rcases max_choice u v with e|e
    · obtain ⟨p,h,k,f⟩ := u₀.some
      exact ⟨p,h,k.trans_le r,f.trans e.symm⟩
    obtain ⟨p,h,k,f⟩ := v₀.some
    exact ⟨p,l.trans h,k,f.trans e.symm⟩
  intro p hp hq
  rcases lt_or_ge p x with lt|ge
  · exact (u₀.high p hp lt).trans (le_max_left _ _)
  exact (v₀.high p (b.trans ge) hq).trans (le_max_right _ _)

def combine (a t : Sparse) (n p : ℕ) (s : Sparse) :=
  let d := p/n
  let i := p%n
  let j := (d-1)*n+i
  if d = 0 then a.value i else max (s.value j) (s.value (j+t.value (d-1)))

def blocks (a t : Sparse) (n h : ℕ) := fill (combine a t n) ((h+1)*n)

theorem blocks_spec (a : Sparse) (lev : d ≤ h) (fit : i + 2^d ≤ n) :
    Major a i (i+2^d) ((blocks a (powers h) n h).value (d*n+i)) := by
  have hi : i < n := by have : 0 < 2^d := (by positivity); omega
  have lt : d*n+i < (h+1)*n := by
    have := Nat.mul_le_mul_right n lev
    rw [Nat.succ_mul]
    omega
  let P (p v : ℕ) := ∀ r u, r ≤ h → u+2^r ≤ n → p = r*n+u → Major a u (u+2^r) v
  refine fill_spec (f := combine a (powers h) n) (n := (h+1)*n) P ?_ (d*n+i) lt d i lev fit rfl
  rintro p _ s st r u rh lim rfl
  have hu : u < n := by have : 0 < 2^r := (by positivity); omega
  have quot : (r*n+u)/n = r := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ (show 0 < n by omega),Nat.div_eq_of_lt hu,zero_add]
  have rest : (r*n+u)%n = u := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hu]
  dsimp only [combine]
  rw [quot,rest]
  cases r with
  | zero => exact Major.one a u
  | succ r =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,powers_eq (Nat.le_of_succ_le rh),
      Nat.add_assoc,pow_succ]
    rw [pow_succ] at lim
    have l := st (r*n+u) (by rw [Nat.succ_mul]; omega) r u (by omega) (by omega) rfl
    have v := st (r*n+(u+2^r)) (by rw [Nat.succ_mul]; omega) r (u+2^r)
      (by omega) (by omega) rfl
    rw [show u+2^r*2 = u+2^r+2^r by omega]
    exact l.merge v (by omega) (by omega) le_rfl

end GMP.Panels.Thick.Maxima

namespace GMP.Panels.Thick.Maxima

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {d p r u v : ℕ} {a t : Sparse}


abbrev Table := Sparse × Sparse × Sparse

def prepare (a : Sparse) (n h : ℕ) : Table :=
  let p := powers h
  (p,logs p n,blocks a p n h)

def get (t : Table) (n i j : ℕ) :=
  let d := t.2.1.value (j-i)
  let len := t.1.value d
  max (t.2.2.value (d*n+i)) (t.2.2.value (d*n+(j-len)))

theorem precise (a : Sparse) (bound : n ≤ 2^h) (lt : i < j) (le : j ≤ n) :
    Major a i j (get (prepare a n h) n i j) := by
  let d := (logs (powers h) n).value (j-i)
  let data := blocks a (powers h) n h
  have log : Covers (j-i) d := logs_ok bound (by omega) (by omega)
  have depth := log.small (h := h) (by omega)
  obtain ⟨left,right⟩ := log
  rw [pow_succ] at right
  change Major a i j
    (max (data.value (d*n+i)) (data.value (d*n+(j-(powers h).value d))))
  rw [powers_eq depth]
  have l := blocks_spec (n := n) (i := i) a depth (by omega)
  have r := blocks_spec (n := n) (i := j-2^d) a depth (by omega)
  rw [Nat.sub_add_cancel (by omega : 2^d ≤ j)] at r
  exact l.merge r (by omega) (by omega) (by omega)

end GMP.Panels.Thick.Maxima

namespace GMP.Panels.Thick.Maxima

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {d p r u v : ℕ} {a t : Sparse}


def raiseCode : Formula Bit (fun z : ℕ × Sparse => raise z.1 z.2) := by
  change Formula Bit (fun z : ℕ × Sparse =>
    let j := z.1-1
    if z.1 = 0 then 1 else 2*Geo.read (z.2,j))
  fixed_formula [Geo.readFormula]

def followCode : Formula Bit (fun z : Sparse × ℕ × Sparse => follow z.1 z.2.1 z.2.2) := by
  change Formula Bit (fun z : Sparse × ℕ × Sparse =>
    let i := z.2.1
    let j := i-1
    let d := Geo.read (z.2.2,j)
    if i ≤ 1 then 0 else if 2*Geo.read (z.1,d) ≤ i then d+1 else d)
  fixed_formula [Geo.readFormula]

def biggest (z : ℕ × ℕ) := max z.1 z.2

def biggestCode : Formula Bit biggest := by
  unfold biggest
  rw [show (fun z : ℕ × ℕ => max z.1 z.2) = (fun z => if z.1 ≤ z.2 then z.2 else z.1)
    from funext fun _ => max_def _ _]
  fixed_formula

def combineCode : Formula Bit (fun z : Sparse × Sparse × ℕ × ℕ × Sparse =>
    combine z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  change Formula Bit (fun z : Sparse × Sparse × ℕ × ℕ × Sparse =>
    let n := z.2.2.1
    let p := z.2.2.2.1
    let d := p/n
    let i := p%n
    let j := (d-1)*n+i
    let e := d-1
    let k := j+Geo.read (z.2.1,e)
    let a := Geo.read (z.2.2.2.2,j)
    let b := Geo.read (z.2.2.2.2,k)
    if d = 0 then Geo.read (z.1,i) else biggest (a,b))
  fixed_formula [Geo.readFormula,biggestCode]

def inspect (z : Table × ℕ × ℕ × ℕ) :=
  get z.1 z.2.1 z.2.2.1 z.2.2.2

def inspectCode : Formula Bit inspect := by
  change Formula Bit (fun z : Table × ℕ × ℕ × ℕ =>
    let n := z.2.1
    let i := z.2.2.1
    let j := z.2.2.2
    let gap := j-i
    let d := Geo.read (z.1.2.1,gap)
    let len := Geo.read (z.1.1,d)
    let x := d*n+i
    let y := d*n+(j-len)
    let l := Geo.read (z.1.2.2,x)
    let r := Geo.read (z.1.2.2,y)
    biggest (l,r))
  fixed_formula [Geo.readFormula,biggestCode]

end GMP.Panels.Thick.Maxima

namespace GMP.Panels.Thick.Maxima

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset

variable {X Y Z : Type} {i j h n m b k w x y : ℕ} {s : Sparse}

variable {d p r u v : ℕ} {a t : Sparse}


section
variable {w n h : X → ℕ} {a p : X → Sparse}

def generate {f : X → ℕ → Sparse → ℕ} (len : Code w n)
    (step : Formula Bit (fun z : (X × ℕ) × Sparse => f z.1.1 z.1.2 z.2)) :
    Linear w n (fun z => fill (f z) (n z)) :=
  Linear.build (Linear.reserve len) len
    (.write (.fixed _ (.pair (.pure .index (.snd (.fst .arg))) step)))

def size (n h : ℕ) := (h+1)*(n+1)

def firstCode (w : X → ℕ) (height : Code w h) :
    Linear w (fun z => h z+1) (fun z => powers (h z)) :=
  generate (f := fun _ => raise) (height.add (.number _ 1))
    (.focus (h := fun z : (X × ℕ) × Sparse => (z.1.2,z.2))
      (.pair (.snd (.fst .arg)) (.snd .arg)) raiseCode)

def secondCode (w : X → ℕ) (length : Code w n) (t : View Bit p) :
    Linear w (fun z => n z+1) (fun z => logs (p z) (n z)) :=
  generate (f := fun z => follow (p z)) (length.add (.number _ 1))
    (.focus (h := fun z : (X × ℕ) × Sparse => (p z.1.1,z.1.2,z.2))
      (.pair (.comp (.fst (.fst .arg)) t) (.pair (.snd (.fst .arg)) (.snd .arg))) followCode)

def thirdCode (w : X → ℕ) (length : View Bit n) (height : Code w h)
    (b : View Bit a) (t : View Bit p) :
    Linear w (fun z => (h z+1)*n z) (fun z => blocks (a z) (p z) (n z) (h z)) := by
  let z : View Bit (fun x : (X × ℕ) × Sparse =>
      (a x.1.1,p x.1.1,n x.1.1,x.1.2,x.2)) :=
    .pair (.comp (.fst (.fst .arg)) b) (.pair (.comp (.fst (.fst .arg)) t)
      (.pair (.comp (.fst (.fst .arg)) length) (.pair (.snd (.fst .arg)) (.snd .arg))))
  exact generate (f := fun x => combine (a x) (p x) (n x))
    ((height.add (.number _ 1)).mul (.fixed _ (.pure .index length))) (.focus z combineCode)

def tableCode (w : X → ℕ) (length : View Bit n) (height : Code w h) (b : View Bit a) :
    Linear w (fun z => size (n z) (h z)) (fun z => prepare (a z) (n z) (h z)) := by
  let begin := (firstCode w height).expand (n := fun z => size (n z) (h z)) fun z => by
    rw [size,Nat.mul_succ]; omega
  let len := (Code.fixed w (.pure .index length)).left Sparse
  let mid := secondCode _ len (p := Prod.snd) (.snd .arg)
  let last := thirdCode _ (.comp (.fst .arg) length) (height.left Sparse)
    (.comp (.fst .arg) b) (p := Prod.snd) (.snd .arg)
  exact begin.extend ((mid.expand (fun z => by rw [size,Nat.succ_mul]; omega)).both
    (last.expand (fun z => by rw [size,Nat.mul_succ]; omega)))

end

end GMP.Panels.Thick.Maxima
