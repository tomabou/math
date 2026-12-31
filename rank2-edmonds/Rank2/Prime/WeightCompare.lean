import Rank2.Prime.WeightLaws

/-! Every remaining three-site equation with an endpoint in the pivot neighborhood reduces to two labels. -/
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
variable {A : Type} [AddCommGroup A] {e : A} {f : Fin m → Fin m → A}

namespace Normal
variable (h : Normal r W e f v)
include h

theorem inner (hi : Edge W i v) (hj : Edge W j v) (p : Eligible W i j k) :
    Valid r W i j k ↔ f k i = f k j := by
  rw [h.angle p,add_sub_assoc,h.both hi hj p.1,add_eq_right,sub_eq_zero]

theorem inside (hi : Edge W i v) (hj : Far W j v) (hk : Edge W k v)
    (p : Eligible W i j k) :
    Valid r W i j k ↔ f k i = f i j - f v j := by
  rw [h.angle p,(h.nearby hk p.2.2 hj).1,h.distant hi p.1 hj,add_zero,
    sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  have he : e + f i j + (e - f v j) = f i j - f v j := by
    rw [show e + f i j + (e - f v j) = (e+e)+(f i j-f v j) by abel,h.twice,zero_add]
  rw [he]

theorem outside (hi : Edge W i v) (hj : Far W j v) (hk : Far W k v)
    (p : Eligible W i j k) :
    Valid r W i j k ↔ f i j = e - f v k - f k j := by
  rw [h.angle p,(h.nearby hi (h.ok.back p.2.1) hk).2,h.distant hi p.1 hj,add_zero,
    sub_eq_iff_eq_add,←sub_eq_iff_eq_add',eq_comm]
  have he : -f v k - f k j - e = e - f v k - f k j := by
    rw [sub_eq_add_neg _ e,show -e = e from neg_eq_of_add_eq_zero_left h.twice]
    abel
  rw [he]

end Normal

def diff (r : Rule) (x y : K) : K :=
  match r with
  | .full => x / y
  | _ => x - y

def step (r : Rule) (K : Type) [Field K] : K :=
  match r with
  | .full => -1
  | _ => 1

def zero (r : Rule) (K : Type) [Field K] : K :=
  match r with
  | .full => 1
  | _ => 0

def raw (r : Rule) (W : Cells m K) (i j : Fin m) : K :=
  match r with
  | .full => if i = j then 1 else F2 W i j
  | _ => if Edge W i j then P W i j else P W j i

def baseF (r : Rule) (W : Cells m K) (v i : Fin m) :=
  if i = v then zero r K else raw r W i v

def normF (r : Rule) (W : Cells m K) (v i j : Fin m) :=
  diff r (diff r (raw r W i j) (baseF r W v i))
    (if Edge W i j then baseF r W v j else zero r K)

structure Codes (r : Rule) (W : Cells m K) (e : A) (f : Fin m → Fin m → A)
    (g : A → K) : Prop extends Laws r W e f where
  inj : Function.Injective g
  difference : ∀ x y, g (x-y) = diff r (g x) (g y)
  origin : g 0 = zero r K
  value : g e = step r K
  represents : ∀ i j, g (f i j) = raw r W i j

namespace Codes
variable {g : A → K} (h : Codes r W e f g)
include h

theorem centerAt (v i : Fin m) : g (base f v i) = baseF r W v i := by
  rw [base,baseF,apply_ite g,h.origin,h.represents]

theorem formula (v i j : Fin m) :
    g (shift W f (base f v) i j) = normF r W v i j := by
  rw [shift,h.difference,h.difference,h.represents,h.centerAt,apply_ite g,h.origin,
    h.centerAt,normF]

theorem normal (hw : Standard W) (ht : Touch r W v) :
    Normal r W e (shift W f (base f v)) v :=
  ⟨h.toLaws.shifted hw _,hw,ht,center W f v⟩

end Codes

end Weight

end Rank2.Prime
