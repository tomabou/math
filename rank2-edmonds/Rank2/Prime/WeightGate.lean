import Rank2.Prime.WeightCodes
import Rank2.Prime.WeightOuter

/-! Five fixed permutations of pair tests suffice, three for group laws and two for one-sided tables. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
namespace Weight
open scoped Classical
variable {v a b : Fin m} {r : Rule} {p : Fin m → Fin m}

inductive Gate where | twins | near | far | side | shift
  deriving DecidableEq

instance : Fintype Gate :=
  ⟨{.twins,.near,.far,.side,.shift},by intro a; cases a <;> simp⟩

instance : Online.Numbered Gate :=
  ⟨5,{
    toFun := fun | .twins => 0 | .near => 1 | .far => 2 | .side => 3 | .shift => 4
    invFun := fun i => match i.val with
      | 0 => .twins | 1 => .near | 2 => .far | 3 => .side | _ => .shift
    left_inv := by intro q; cases q <;> rfl
    right_inv := by intro i; fin_cases i <;> rfl
  }⟩

instance : Online.Address Gate where
  span := Online.Numbered.size Gate
  key i := (Online.Numbered.code i).val
  lt i := (Online.Numbered.code i).isLt
  inj _ _ h := Online.Numbered.code.injective (Fin.ext h)

namespace Gate
open BoolMM

def active (r : Rule) (q : Gate) : Bool :=
  match r,q with
  | .half,.side | .half,.shift => true
  | .half,_ | _,.side | _,.shift => false
  | _,_ => true

def lhs (q : Gate) (W : Cells m K) (v : Fin m) : Relation m :=
  match q with
  | .twins => fun i k => Edge W i v ∧ Edge W i k
  | .near => fun k i => Edge W i v ∧ Edge W k v ∧ Edge W i k
  | _ => fun i j => Edge W i v ∧ Far W j v ∧ Far W i j

def mid (q : Gate) (W : Cells m K) (v : Fin m) : Relation m :=
  match q with
  | .twins => fun k j => Edge W j v ∧ Edge W j k
  | .near => fun i j => Far W j v ∧ Far W i j
  | .far => fun j k => Far W k v ∧ Edge W j k
  | _ => fun j k => Edge W j k

def rhs (q : Gate) (W : Cells m K) : Relation m :=
  match q with
  | .twins => fun i j => Far W i j
  | .near => fun k j => Edge W j k
  | _ => fun i k => Edge W i k

def source (q : Gate) (r : Rule) (W : Cells m K) (v : Fin m) : Values m K :=
  let f := normF r W v
  match q with
  | .twins => fun i k => f k i
  | .near => fun k i => f k i
  | .far => fun i j => f i j
  | .side => Panel.alpha W v
  | .shift => Panel.beta W v

def target (q : Gate) (r : Rule) (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) :
    Values m K :=
  let f := normF r W v
  match q with
  | .twins => fun k j => f k j
  | .near => fun i j => diff r (f i j) (f v j)
  | .far => fun j k => diff r (diff r (step r K) (f v k)) (f k j)
  | .side => Panel.alpha' W v p
  | .shift => Panel.beta' W v p

def bad (q : Gate) (r : Rule) (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) :
    Test m :=
  mismatch (q.lhs W v) (q.mid W v) (q.rhs W) (q.source r W v) (q.target r W v p)

def decode {A : Type} (q : Gate) (a b c : A) :=
  match q with
  | .twins => (a,c,b)
  | .near => (b,c,a)
  | _ => (a,b,c)

def decoded (q : Gate) (r : Rule) (W : Cells m K) (a b c : Fin m) :=
  let y := q.decode a b c
  r.Bad W y.1 y.2.1 y.2.2

end Gate

def Checked (r : Rule) (W : Cells m K) (v : Fin m) (p : Fin m → Fin m) :=
  ∀ q : Gate, q.active r = true → ∀ a b c, ¬q.bad r W v p a b c

def Adjusted (r : Rule) (W : Cells m K) (v : Fin m) :=
  ∃ (A : Type) (_ : AddCommGroup A) (e : A) (f : Fin m → Fin m → A) (g : A → K),
    Normal r W e f v ∧ Function.Injective g ∧ (∀ x y, g (x-y) = diff r (g x) (g y)) ∧
    g e = step r K ∧ ∀ i j, g (f i j) = normF r W v i j

theorem adjusted (hw : Standard W) (hs : Straight W) (hr : r.Assumes W)
    (hd : Touch r W v) (hn : r ≠ .half) : Adjusted r W v := by
  obtain ⟨A,ha,e,f,g,h⟩ := representable hw hs hr hn
  exact ⟨A,ha,e,_,g,h.normal hw hd,h.inj,h.difference,h.value,h.formula v⟩

theorem Adjusted.twins (h : Adjusted r W v)
    (hi : Edge W i v) (hj : Edge W j v) (he : Eligible W i j k) :
    Valid r W i j k ↔ normF r W v k i = normF r W v k j := by
  obtain ⟨A,ha,e,f,g,h,hg,_,_,hu⟩ := h
  rw [h.inner hi hj he,←hu,←hu,hg.eq_iff]

theorem Adjusted.near (h : Adjusted r W v)
    (hi : Edge W i v) (hj : Far W j v) (hk : Edge W k v) (he : Eligible W i j k) :
    Valid r W i j k ↔ normF r W v k i = diff r (normF r W v i j) (normF r W v v j) := by
  obtain ⟨A,ha,e,f,g,h,hg,hd,_,hu⟩ := h
  rw [h.inside hi hj hk he,←hu,←hu,←hu,←hd,hg.eq_iff]

theorem Adjusted.far (h : Adjusted r W v)
    (hi : Edge W i v) (hj : Far W j v) (hk : Far W k v) (he : Eligible W i j k) :
    Valid r W i j k ↔ normF r W v i j =
      diff r (diff r (step r K) (normF r W v v k)) (normF r W v k j) := by
  obtain ⟨A,ha,e,f,g,h,hg,hd,hv,hu⟩ := h
  rw [h.outside hi hj hk he,←hu,←hu,←hu,←hv,←hd,←hd,hg.eq_iff]

end Weight

end Rank2.Prime
