import Rank2.Large.Order
import Rank2.Large.Aligned
import Rank2.Large.Tally

/-! Reading the signature of a label. Each colour query probes the
two small key arrays, decodes their joint address, then verifies the
proposed relation by multiplication and equality tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Look
open Matrix Code Run Finset Forest Rank2.Large.Dense

variable {X T C U K : Type} [Field K] [DecidableEq K]
  [Fintype X] [Online.Address X] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U] [Fintype C] [Online.Address C] [DecidableEq X] [DecidableEq U] [DecidableEq C]
  {l b : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
  {Y : C × Bool → Matrix U T K} {g : Gauge K} {x y : X}

abbrev Screen (C U T : Type) := Family (C × Bool) U T

def value (s : C × Bool) (i : U) (t : T) : Code (Screen C U T) Scalar :=
  get (.atIdx .arg s) i t

def locate (M : Marking X T C) (x : X) (c : C) (b : Bool) (i : U) :
    Code (Screen C U T) Flag :=
  Tests.neg (.isZero (value (c,b) i (M.tag x)))

def mismatch (k : Keys X U l) (M : Marking X T C) (x y : X) (i : (C × Bool) × U) :
    Code (Screen C U T) Flag :=
  let a := value (M.colour y,false) (k.key false y) (M.tag x)
  let u := value i.1 i.2 (M.tag x)
  let v := value i.1 i.2 (M.tag y)
  Tests.neg (.isZero (.sub u (.mul a v)))

def aligned (k : Keys X U l) (M : Marking X T C) (x y : X) : Code (Screen C U T) Flag :=
  Tests.neg (anyAll (mismatch k M x y))

def chunk (C U : Type) [Fintype C] [Fintype U] :=
  Fintype.card C*2*Fintype.card U*25 + 3

def high (b : ℕ) := 3*b+5

omit [DecidableEq U] [DecidableEq C] [Online.Address T] [Online.Address U] [Online.Address C] in
theorem value_ok (hy : ∀ i, Small g b (Y i)) (s : C × Bool) (i : U) (t : T) :
    Gives g (value s i t) (lift Y) (Y s i t) 6 b := by
  exact ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hy _ _ _⟩

omit [DecidableEq U] [DecidableEq C] [Fintype X] [DecidableEq X] [Online.Address X] [Online.Address T] [Online.Address U] [Online.Address C] in
theorem locate_ok (hy : ∀ i, Small g b (Y i)) (M : Marking X T C)
    (x : X) (c : C) (d : Bool) (i : U) :
    Tests (locate M x c d i) (height g) (lift Y)
      (Y (c,d) i (M.tag x) ≠ 0) 9 b :=
  (Tests.zero (value_ok hy (c,d) i (M.tag x)).meets).not

omit [Fintype X] [DecidableEq X] [DecidableEq C] [DecidableEq U] [Online.Address X] [Online.Address T] [Online.Address U] [Online.Address C] in
theorem mismatch_ok (hy : ∀ i, Small g b (Y i)) (k : Keys X U l)
    (M : Marking X T C) (x y : X) (i : (C × Bool) × U) :
    Tests (mismatch k M x y i) (height g) (lift Y)
      (Y i.1 i.2 (M.tag x) ≠ Identifies.ratio k M Y x y * Y i.1 i.2 (M.tag y)) 23 (high b) := by
  have hu := value_ok hy i.1 i.2 (M.tag x)
  have hv := value_ok hy i.1 i.2 (M.tag y)
  have ha := value_ok hy (M.colour y,false) (k.key false y) (M.tag x)
  exact ((Tests.zero (hu.sub (ha.mul hv)).meets).not.iff
    (not_congr sub_eq_zero)).weaken le_rfl (by unfold high; omega)

omit [Fintype X] [DecidableEq X] [DecidableEq C] [Online.Address X] [Online.Address T] in
theorem aligned_ok (hy : ∀ i, Small g b (Y i)) (h : Identifies k M S Y)
    (hx : x ∈ S) (hy' : y ∈ S) :
    Tests (aligned k M x y) (height g) (lift Y) (Collinear M Y x y) (chunk C U) (high b) := by
  have ht := (anyAll_spec (mismatch_ok hy k M x y)).not
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at ht
  apply ht.iff
  rw [h.compare hx hy']
  constructor
  · intro hh i u
    by_contra hv; exact hh ⟨(i,u),hv⟩
  · rintro hh ⟨⟨i,u⟩,hv⟩; exact hv (hh i u)

end Rank2.Large.Look
