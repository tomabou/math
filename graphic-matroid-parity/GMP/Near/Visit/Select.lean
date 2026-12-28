import GMP.Near.Visit.Deepest
import GMP.Near.Route.Check

/-!
# A fixed array of second-coordinate candidates

The scalar formula projects a serial number to two event numbers,
one side and one of 77 local choices. Validation is applied to the
result, so the generator needs no exceptional-case logic.
-/

namespace GMP.Near.Visit

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Fixed GMP.Near.Digits

def Selected (x : Frame) (t : Book) (b : ℕ) (p : Code) :=
  Good x p ∧ name x p = t.1 ∧ Allowed x t.2.1 b p

abbrev Request := Frame × Book × ℕ

def selected (b : ℕ) (y : Frame × Book × Code) :=
  admissible (y.1,y.2.2) && decide (name y.1 y.2.2 = y.2.1.1) &&
    allowed b (y.1,y.2.1.2.1,y.2.2)

def wing (x : Frame) (u : ℕ) (d : Bool) (j : ℕ) :=
  if j = 0 then full u else if j = 1 then term u d else full (x.down u d)

def localChoice (x : Frame) (u v : ℕ) (d : Bool) (i : ℕ) :=
  if i < 3 then wing x u d i else
  let w := x.down u d
  let k := (i-3)/2
  let s := decide ((i-3)%2 = 1)
  slot (x,w,v,k,s)

def choices (b : ℕ) := ((b*b+1)*(b*b+1)*2)*77

def pick (b : ℕ) (y : Request) :=
  let t := y.2.1
  let i := y.2.2
  let u := vertex b t (i/77/2/(b*b+1))
  let v := vertex b t (i/77/2%(b*b+1))
  let d := decide (i/77%2 = 1)
  localChoice y.1 u v d (i%77)

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def selectedFormula (b : ℕ) : Formula F (selected b) := by
  fixed_formula [admitsFormula (F := F),allowedFormula (F := F) b]

def pickFormula (b : ℕ) : Formula F (pick b) := by
  fixed_formula [slotFormula (F := F)]

end Syntax

variable {x : Frame} {R K b u v i j k l a d : ℕ} {t : Book} {p : Code}

theorem selected_iff : selected b (x,t,p) = true ↔ Selected x t b p := by
  simp only [selected,Bool.and_eq_true,decide_eq_true_eq,good_iff,allowed_iff,and_assoc,Selected]

theorem pack_lt (hi : i < a) (hj : j < d) : i*d+j < a*d := by
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_right d hi)
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left hj _

theorem pick_covers (x : Frame) (t : Book) (hj : j ≤ b*b) (hk : k ≤ b*b) (side : Bool)
    (hl : l < 77) :
    ∃ i < choices b, pick b (x,t,i) = localChoice x (vertex b t j) (vertex b t k) side l := by
  have hj' := Nat.lt_succ_of_le hj
  have hk' := Nat.lt_succ_of_le hk
  have lt := Nat.lt_succ_of_le (Bool.toNat_le side)
  refine ⟨_,pack_lt (pack_lt (pack_lt hj' hk') lt) hl,?_⟩
  simp only [pick,pair_div _ hl,pair_mod _ hl,pair_div _ lt,pair_mod _ lt,pair_div _ hk',
    pair_mod _ hk']
  cases side <;> rfl

def Picked (x : Frame) (t : Book) (b i : ℕ) :=
  ∃ j < choices b, Selected x t b (pick b (x,t,j)) ∧ zone x (pick b (x,t,j)) i

theorem picked (hk : k < choices b) (eq : pick b (x,t,k) = p) (ok : Selected x t b p)
    (hit : zone x p i) : Picked x t b i :=
  ⟨k,hk,eq.symm ▸ ok,eq.symm ▸ hit⟩

theorem wing_picked (hj : j ≤ b*b) (side : Bool) (hl : l < 3)
    (eq : wing x (vertex b t j) side l = p)
    (ok : Selected x t b p) (hit : zone x p i) : Picked x t b i := by
  obtain ⟨k,hk,f⟩ := pick_covers x t hj hj side (hl.trans (show 3 < 77 by decide))
  rw [localChoice,ite_eq_left hl,eq] at f
  exact picked hk f ok hit

theorem band_picked (hj : j ≤ b*b) (hk : k ≤ b*b) (d : Bool) (hl : l ≤ 36) (s : Bool)
    (eq : slot (x,x.down (vertex b t j) d,vertex b t k,l,s) = p)
    (ok : Selected x t b p) (hit : zone x p i) : Picked x t b i := by
  have bit := Bool.toNat_le s
  have low : ¬l*2+s.toNat+3 < 3 := by omega
  have high : l*2+s.toNat+3 < 77 := by omega
  obtain ⟨a,ha,f⟩ := pick_covers x t hj hk d high
  have lt := Nat.lt_succ_of_le bit
  simp only [localChoice,ite_eq_right low,Nat.add_sub_cancel,pair_div _ lt,pair_mod _ lt] at f
  have same : decide (s.toNat = 1) = s := by cases s <;> rfl
  rw [same,eq] at f
  exact picked ha f ok hit

end GMP.Near.Visit
