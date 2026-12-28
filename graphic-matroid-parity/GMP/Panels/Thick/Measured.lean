import GMP.Panels.Thick.Mixed

/-!
# Charged inserts and lookups for the two measures

Every traversal of a grid or high-radix table is implemented by scalar
loops. The loop for the high-radix updates iterates over rows, endpoints
and subdivisions in that order. Its total length is exposed to the tariff.
-/

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


def through {v : X × Y → ℕ} {g : X × Y → Z}
    (p : Code w f) (q : Code v g) (le : ∀ x, v (x,f x) ≤ w x) :
    Code w (fun x => g (x,f x)) where
  run := Fixed.pass p.run q.run
  checked := checkedPass p.checked q.checked
  value x := by simp only [Fixed.pass,Cost.bind,p.value,q.value]
  time := (p.time.add (q.time.change (fun x => (x,(p.run x).1))
    (fun x => by rw [p.value]; exact le x))).plus 1

def before {v : Y → ℕ} {g : Y → Z}
    (p : Code w f) (q : Code v g) (le : ∀ x, v (f x) ≤ w x) :
    Code w (fun x => g (f x)) :=
  through p (q.refocus (front := fun z : X × Y => z) (rear := id)
    (u := fun z => v z.2) .arg .arg (fun _ => rfl) (fun _ => le_rfl)) le

def parityCode : Formula Bit parity := by unfold parity; fixed_formula
def bandCode : Formula Bit (fun z : ℕ × Bool => band z.1 z.2) := by unfold band; fixed_formula
def weightCode : Formula Bit weight := by
  let z : Formula Bit (fun r : Bit => decide (r=0)) := .lift (.isZero .arg)
  refine ⟨z.neg.toNat.run,z.neg.toNat.check,?_⟩
  intro r
  rw [z.neg.toNat.value]
  by_cases m : r=0 <;> simp [m,weight]
def stampCode : Formula Bit (fun z : Array Tree.Row × ℕ => stampAt z.1 z.2) := by
  unfold stampAt convert
  fixed_formula

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


abbrev Stand := Sparse × Dial × ℕ × Array Tree.Row × Plugs.Units
abbrev Args := ℕ × ℕ × ℕ × ℕ × ℕ

def rise (z : Stand) := slices z.2.1
def old (z : Stand) (i : Bool) :=
  stampAt z.2.2.2.1 (if i then z.2.2.2.2.1 else z.2.2.2.2.2)

def aim (i j : Bool) (z : Stand) : Args :=
  let v := old z i
  let p := z.2.1
  (slices p,level p,scale p,band z.2.2.1 (!v.1),there (scale p) v j)

def aimCode (i j : Bool) : Formula Bit (aim i j) := by
  unfold aim
  cases i <;> cases j <;>
    simp only [old,slices,level,scale,band,there,slot,tip,ite_true,ite_false,
      Bool.false_eq_true]
  all_goals unfold stampAt convert
  all_goals fixed_formula

def seek (i j : Bool) : Code rise (fun z => tick z.2.1 z.2.2.1 (old z i) j z.1) := by
  let pre := fun z : Stand × Args => (z.1.2,z.1.1,z.2)
  let post := fun z : (Dial × ℕ × Array Tree.Row × Plugs.Units) × Digits.Search =>
    ((z.2.1,z.1),z.2.2)
  let q := (Digits.lookup false).refocus (front := pre) (rear := post)
    (u := fun z : Stand × Args => z.2.1) (by unfold pre;certify_cost)
    (by unfold post;certify_cost) (fun _ => rfl) (fun _ => le_rfl)
  exact (through (.fixed rise (aimCode i j)) q (fun _ => le_rfl)).map parityCode

def survey (i : Bool) : Code rise (fun z => look z.2.1 z.2.2.1 (old z i) z.1) :=
  ((seek i true).both (seek i false)).map Rays.plusCode

def weighted : Code rise (fun z => single z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 z.1) :=
  ((survey true).both (survey false)).map Rays.plusCode

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


abbrev Joint := Stand × Rays.Print
def tall (z : Joint) := depthD z.1.2.1
def now (z : Joint) (i : Bool) := if i then z.2.1 else z.2.2

def resolve (z : Joint × Bool × Bool × Bool × Bool) : Grid.Key :=
  let p := z.1.1.2.1
  let a := old z.1.1 z.2.1
  let b := now z.1 z.2.2.1
  ((depthD p,scale p),band z.1.1.2.2.1 (!a.1),there (scale p) a z.2.2.2.1,
    there (scale p) b z.2.2.2.2)

def finalStep (z : (Joint × ℕ) × Bool × Bool) : Bit :=
  gate (old z.1.1.1 z.2.1) (now z.1.1 z.2.2) (parity z.1.2)

def resolveCode : Formula Bit resolve := by
  unfold resolve depthD scale old now band there slot tip stampAt convert
  fixed_formula

def finalCode : Formula Bit finalStep := by
  let q := fun z : (Joint × ℕ) × Bool × Bool =>
    (old z.1.1.1 z.2.1,now z.1.1 z.2.2,parity z.1.2)
  let r := fun z : Rays.Stamp × Rays.Stamp × Bit =>
    if z.2.1.1.toNat = (!z.1.1).toNat then z.2.2 else 0
  have flag (a b : Rays.Stamp) (v : Bit) : gate a b v = r (a,b,v) := by
    cases ha : a.1 <;> cases hb : b.1 <;> simp [gate,ha,hb,r]
  have eq : finalStep = fun z => r (q z) := by
    funext z
    exact flag _ _ _
  rw [eq]
  refine Formula.comp (f := q) ?_ ?_
  · unfold q old now parity stampAt convert
    fixed_formula
  unfold r
  fixed_formula

def scan (i j r t : Bool) :
    Code tall (fun z => sweep z.1.2.1 z.1.2.2.1 (old z.1 i) (now z j) r t z.1.1) := by
  let arg := fun z : Joint => (z,i,j,r,t)
  let q := fun z : Joint × ℕ => (z,i,j)
  let flags : View Bit arg :=
    .pair .arg (.pair (.lit .bit i) (.pair (.lit .bit j) (.pair (.lit .bit r) (.lit .bit t))))
  let labels : View Bit q := .pair .arg (.pair (.lit .bit i) (.lit .bit j))
  let a := Grid.lookup (data := fun z : Joint => z.1.1)
    (.fst (.fst .arg)) (.fixed tall (.focus flags resolveCode)) (Poly.param tall)
  exact a.after (Formula.focus labels finalCode)

def spots (i j : Bool) :
    Code tall (fun z => spot z.1.2.1 z.1.2.2.1 (old z.1 i) (now z j) z.1.1) :=
  (((scan i j true true).both (scan i j true false)).both
    ((scan i j false true).both (scan i j false false))).map Rays.totalCode

def mixed : Code tall (fun z => across z.1.2.1 z.1.2.2.1 z.1.2.2.2.1 z.1.2.2.2.2 z.2 z.1.1) :=
  (((spots true true).both (spots true false)).both
    ((spots false true).both (spots false false))).map Rays.totalCode

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


def sample (A : Array Sample) (i : ℕ) :=
  A[i]?.getD (0,0,(false,0,0),false,0,0)

theorem add_sweep {f : ℕ → X → X} (N R : ℕ) (x : X) :
    Micro.sweep f x (N+R) = Micro.sweep (fun j => f (N+j)) (Micro.sweep f x N) R := by
  induction R with
  | zero => rfl
  | succ R ih => rw [← Nat.add_assoc,Micro.sweep,ih];rfl

theorem layered (N R : ℕ) (f : ℕ → ℕ → X → X) (x : X) :
    Micro.sweep (fun i => f (i/R) (i%R)) x (N*R) =
      Micro.sweep (fun i y => Micro.sweep (f i) y R) x N := by
  induction N with
  | zero => rw [Nat.zero_mul]; rfl
  | succ N ih =>
    rw [Nat.succ_mul,add_sweep,ih]
    conv_rhs => rw [Micro.sweep]
    apply Grid.swept
    intro i hi y
    have hr := Nat.zero_lt_of_lt hi
    rw [Nat.mul_comm N R,Nat.mul_add_div hr,Nat.div_eq_of_lt hi,Nat.add_zero,
      Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem array_induction {P : Array X → Prop} (a : Array X)
    (zero : P #[]) (step : ∀ (A : Array X) (u : X), P A → P (A.push u)) : P a := by
  cases a with
  | mk l =>
    induction l using List.reverseRecOn with
    | nil => exact zero
    | append_singleton l a ih =>
      have eq : (⟨l⟩ : Array X).push a = ⟨l ++ [a]⟩ := by
        apply Array.toList_inj.mp; simp
      rw [← eq]; exact step _ _ ih

theorem adjacent (f : Sample → X → X) (A : Array Sample) (u : Sample) (x : X) :
    Micro.sweep (fun i => f (sample (A.push u) i)) x (A.push u).size =
    f u (Micro.sweep (fun i => f (sample A i)) x A.size) := by
  rw [Array.size_push,Micro.sweep]
  have eq : sample (A.push u) A.size = u := by simp [sample]
  rw [eq]
  apply congrArg
  apply Grid.swept
  intro i hi y
  simp [sample,Array.getElem?_push,hi.ne]

theorem parcel_array (p : Dial) (A : Array Sample) :
    parcel p A.toList =
      (Micro.sweep (fun i => paint p (sample A i)) (init p).1 A.size,
       Micro.sweep (fun i => tint p (sample A i)) (init p).2 A.size) := by
  induction A using array_induction with
  | zero => rfl
  | step A u ih =>
    have eq : parcel p (A.push u).toList = feed p (parcel p A.toList) u := by
      simp [parcel]
    rw [eq,ih,adjacent,adjacent]; rfl

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


def locate {v : Y → ℕ} {g : Y × S → S} (arg : Code w f) (body : Edit v g)
    (le : ∀ x, v (f x) ≤ w x) :
    Edit w (fun z => g (f z.1,z.2)) where
  run z := Cost.bind (arg.run z.1) (fun y => body.run (y,z.2))
  checked := by
    have ren : Move Bit (fun z : (X × S) × Y => (z.1.1,z.2,z.1.2)) := by certify_cost
    exact .pipe (checkedLeft arg.checked)
      (.input ren (.frame (body.checked.output .snd)))
  value z := by rw [bind_val,body.value,arg.value]
  time := by
    let u := fun z : X × S => w z.1
    let l : X × S → Y × S := fun z => ((arg.run z.1).1,z.2)
    exact ((arg.time.change (v := u) Prod.fst (fun _ => le_rfl)).add
      (body.time.change l (fun z => by unfold l; rw [arg.value]; exact le _))).plus 1

abbrev Plan := Dial × Array Sample
def width (z : Plan) := slices z.1 + depthD z.1

def bars (p : Dial) (A : Array Sample) (r j : ℕ) (s : Sparse) :=
  let u := sample A (r/2)
  Digits.stripe false (slices p) (level p) (scale p) (band u.1 u.2.2.1.1)
    (here (scale p) u.2.2.1 (decide (r%2=1))) (weight u.2.1) j s (slices p)

def beams (z : Plan × ℕ) : Digits.Change × ℕ :=
  let p := z.1.1
  let r := z.2/level p
  let u := sample z.1.2 (r/2)
  ((slices p,level p,scale p,band u.1 u.2.2.1.1,
    here (scale p) u.2.2.1 (decide (r%2=1)),weight u.2.1),z.2%level p)

def slots (z : Plan) := z.2.size*2*level z.1

def beamsCode : Formula Bit beams := by
  unfold beams sample slices level scale band here slot tip
  fixed_formula [weightCode]

def ray : Edit (fun z : Plan × ℕ => width z.1)
    (fun z => bars z.1.1.1 z.1.1.2 (z.1.2/level z.1.1.1) (z.1.2%level z.1.1.1) z.2) :=
  locate (.fixed _ beamsCode) (Digits.lines false) (fun _ => Nat.le_add_right _ _)

theorem stripe_sweep (z : Plan) (s : Sparse) :
    Micro.sweep (fun i => bars z.1 z.2 (i/level z.1) (i%level z.1)) s (slots z) =
      Micro.sweep (fun i => paint z.1 (sample z.2 i)) s z.2.size := by
  rw [slots,layered]
  have eq : (fun r x => Micro.sweep (bars z.1 z.2 r) x (level z.1)) =
      (fun r => charge z.1 (sample z.2 (r/2)) (decide (r%2=1))) := rfl
  rw [eq,layered z.2.size 2 (fun i j => charge z.1 (sample z.2 i) (decide (j=1)))]
  rfl

def barsCode : Linear width slots
    (fun z => Micro.sweep (fun i => paint z.1 (sample z.2 i)) (init z.1).1 z.2.size) := by
  refine (Linear.build (init := fun z => (init z.1).1) ?_ ?_ ray).cast (fun z => stripe_sweep z _)
  · refine Linear.reserve (n := fun z : Plan => Digits.space (slices z.1) (level z.1)
      (scale z.1)) (.fixed _ ?_)
    unfold Digits.space slices level scale; fixed_formula
  exact .fixed _ (by unfold slots level; fixed_formula)

end GMP.Panels.Thick.Measure

namespace GMP.Panels.Thick.Measure

open GMP.Near GMP.Cost GMP.Near.Micro GMP.Near.Fixed GMP.Near.Geo GMP.Queries.Digit
open GMP.Reduction.ArrayCode Finset
variable {X Y Z S : Type} {w m n : X → ℕ} {f : X → Y} {g : X → Z}
  {c : X → Ancestry.Charts} {T : X → Sparse} {H u v : X → ℕ} {test : X → ℕ → Bool}

open GMP.Panels.Thick.Navigation


variable {N : ℕ}

open GMP.Rays
variable {a b c d : Rays.Stamp} {x y z : ℕ} {i j : Bool} {s : Sparse}
variable {p : Dial} {u : Sample} {o : ℕ} {A : Array Sample} {L : List Sample}


def chip (z : (Plan × ℕ) × Bool × Bool) : Grid.Key :=
  let p := z.1.1.1
  let u := sample z.1.1.2 z.1.2
  ((depthD p,scale p),band u.1 u.2.2.1.1,here (scale p) u.2.2.1 z.2.1,
      here (scale p) u.2.2.2 z.2.2)

def chipCode : Formula Bit chip := by
  unfold chip depthD scale band here slot tip sample
  fixed_formula

def traceCode (i j : Bool) : Edit (fun z : Plan × ℕ => width z.1)
    (fun z => Measure.trace z.1.1.1 (sample z.1.1.2 z.1.2) i j z.2) :=
  Grid.update (p := fun z => chip (z,i,j))
    (.fixed _ (.focus (.pair .arg (.lit (.pair .bit .bit) (i,j))) chipCode))
    ((Poly.param _).mono (fun _ => Nat.le_add_left _ _))

def tintCode : Edit (fun z : Plan × ℕ => width z.1)
    (fun z => tint z.1.1.1 (sample z.1.1.2 z.1.2) z.2) :=
  (((traceCode false false).pipe (traceCode false true)).pipe
    (traceCode true false)).pipe (traceCode true true)

def gridCode : Linear width (fun z => z.2.size)
    (fun z => Micro.sweep (fun i => tint z.1 (sample z.2 i)) (init z.1).2 z.2.size) := by
  refine Linear.build (m := fun z : Plan => z.2.size) (init := fun z => (init z.1).2) ?_ (.fixed _ (by fixed_formula)) tintCode
  refine Linear.reserve (n := fun z : Plan => Grid.space (depthD z.1)
    (scale z.1)) (.fixed _ ?_)
  unfold Grid.space depthD scale;fixed_formula

def parcelCode : Linear width (fun z => slots z + z.2.size)
    (fun z => parcel z.1 z.2.toList) :=
  ((barsCode.expand (n := fun z => slots z + z.2.size) (fun _ => Nat.le_add_right _ _)).both
    (gridCode.expand (fun _ => Nat.le_add_left _ _))).cast
      (fun z => (parcel_array z.1 z.2).symm)

theorem parcel_fee : ∃ C e, ∀ z : Plan,
    (parcelCode.run z).2 ≤ C*(width z+1)^e * ((2*level z.1+1)*z.2.size+1) := by
  obtain ⟨_,⟨C,e,h⟩,fee⟩ := parcelCode.time
  refine ⟨C,e,fun z => (fee z).trans ?_⟩
  have eq : slots z + z.2.size = (2*level z.1+1)*z.2.size := by unfold slots;ring
  rw [eq]
  exact Nat.mul_le_mul_right _ (h _)

end GMP.Panels.Thick.Measure
