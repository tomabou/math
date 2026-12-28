import WeightedEdmonds.Search.Requests
import WeightedEdmonds.Search.Trials

/-!
# Instantiating the deterministic controller from an installed blueprint
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost Weighted.Gauss WScaling.Change WScaling.Change.Search WScaling.Interface
open WSlope.Global
open scoped Classical

variable {K k L Γ I : Type} [Field K] [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {H : K → ℕ} [Work H k] {u : Valuation L Γ} {res : Data u k} {T : L}
    {l : Series res T} [Algebra k L] [Fintype I] [DecidableEq k] [DecidableEq I]
    [Infinite k] {n a d g : ℕ} {f : I → WSlope.Test (Local a d) k}
    {store : Stored n a d (WScaling.Change.Rows f) k}
    {q : Family n store.prec k}
    {hq : PerDegree d q} {ha : algebraMap k L = l.base} {hp : 0 < store.prec}

theorem installReady (U : Blueprint n d L) (guard : Guard n k)
    (hy : U.firstCost guard < (gridSet H g : Finset k).card)
    (Z : Pooled (U.install guard (gridSet H g) hy) l q hq ha hp a)
    (he : Evaluates q (recall store).sample)
    (hc : U.firstCost guard + tailBill n store.prec U.limit d
      (degreeCap Z) (unitCount Z) < g) :
    Ready H (l.ramified U.height) d (degreeCap Z) U.limit U.width U.B q guard g
      (copies n store.prec U.limit d (degreeCap Z) (unitCount Z))
      (maxSteps n store.prec U.limit d (degreeCap Z) (unitCount Z) U.height)
      (finalGoal f store) := by
  apply certificate Z he rfl
  apply paid_extra (l.ramified U.height) q hq U guard _ hy
  rwa [grid_card]

end ValueSearch

end

/-!
# The fixed determinant parameters and one grid charge

The charge of the numerical mask array already covers the earlier
charge for the existence-only auxiliary list. Only the first guarded
point and the controller charge need to be budgeted.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch.Pencil

open Weighted.Capacity Weighted.Budget WeightedCube.Carrier
open Cost
open scoped Classical

def depth (s d floor : ℕ) :=
  upper (Weighted.Capacity.limit s d floor)
    (blockDegree d (degree d floor) (probeDegree d (degree d floor)))

def units (s d floor size : ℕ) :=
  (height s d floor).factorial * upper (Weighted.Capacity.limit s d floor)
    (blockCount s d size (degree d floor) (probeSize d (degree d floor)))

def fee (m prec s d floor size : ℕ) :=
  tailBill m prec (Weighted.Capacity.limit s d floor) d (depth s d floor)
    (units s d floor size)

def rounds (m prec s d floor size : ℕ) :=
  maxSteps m prec (Weighted.Capacity.limit s d floor) d (depth s d floor)
    (units s d floor size) (height s d floor)

theorem fee_covers (m prec s d floor size : ℕ) :
    supplement m prec s d floor size ≤ fee m prec s d floor size := by
  let L := Weighted.Capacity.limit s d floor
  let D := depth s d floor
  let a := units s d floor size
  let h := rowsLimit d L D
  have ht : 1 ≤ h := (Nat.choose_pos (Nat.le_add_left D ((d+1)^0 + 0))).trans_le
    (inside (Nat.zero_le L) (fun t ↦ ((d+1)^t + t + D).choose D))
  let n := copies m prec L d D a
  have h₀ : (m+1)^L * prec * a ≤ n := (Nat.le_mul_of_pos_right _ ht).trans
    (Nat.le_succ _)
  have h₁ : n ≤ 2*(n+1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have h₂ : 2*(n+1) ≤ (2*(n+1))^h := by
    simpa using (Nat.pow_le_pow_right (Nat.mul_pos (by decide : 0 < 2) (Nat.succ_pos n)) ht)
  have h₃ : (2*(n+1))^h ≤ attempts m L d D n :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos L) (by positivity))
  have he : supplement m prec s d floor size = ((m+1)^L * prec * a) * (d*D) := by
    unfold supplement bill Weighted.Budget.count
    change _ * (d*D) = _
    apply congrArg (· * (d*D))
    unfold a units L
    ac_rfl
  rw [he]
  exact Nat.mul_le_mul_right _ ((h₀.trans (h₁.trans (h₂.trans h₃))).trans (Nat.le_succ _))

end ValueSearch.Pencil

end

/-!
# The determinant-specific certificate for the costed selection

An explicit family of common tests supplies the sole guard hypothesis.
The auxiliary choices in the mathematical proof are entirely internal.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch.Pencil

open Weighted.Capacity WeightedCube.Carrier MvPolynomial Weighted.Gauss
open WScaling.Polynomial WScaling.Change WScaling.Change.Search WScaling.Interface
open WScaling.Change.Schedule WSlope.Global Cost
open scoped Classical

variable {K k L Γ : Type} [Field K] [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {H : K → ℕ} [Work H k] {u : Valuation L Γ} {res : Data u k} {T : L}
    (l : Series res T) [Algebra k L] [Infinite L]
    (ha : algebraMap k L = l.base) {m d s floor size N g : ℕ}
    (M : Square N k) (A : Fin m → Square N k) (hr : ∀ i, (A i).rank ≤ d)
    {p : WScaling.Weight m} {v : WScaling.State m k}
    (hv : WScaling.Valid (terms (pencil M A).det) p v)
    (hd : ∀ i, degreeOf i (pencil M A).det ≤ d)
    (hs : 0 < s) (h1 : 1 ≤ d)
    (guard : Guard m k)
    (hy : (blueprint L m s d floor h1).firstCost guard < (gridSet H g : Finset k).card)

abbrev installed := (blueprint L m s d floor h1).install guard (gridSet H g) hy

def offerPooled (P : ℕ) (hp : 0 < P)
    (hg : (blueprint L m s d floor h1).firstCost guard + fee m P s d floor size < g)
    (prep : ((installed h1 guard hy).mesh l (current (pencil M A).det p v.mu P)
      (current_degree hd _ _ _) ha hp).Prepared s size) :
    Pooled (installed h1 guard hy) l (current (pencil M A).det p v.mu P)
      (current_degree hd _ _ _) ha hp s where
  s := s
  size := size
  counts := probeSize d (degree d floor)
  degrees := probeDegree d (degree d floor)
  positive := hs
  j := sizes s d floor
  mono := sizes_mono s d floor
  large := show (schema s d floor).cutoff ≤ scanWidth s d floor from le_max_left ..
  deep := le_rfl
  cover := le_rfl
  grow := sizes_grow s d floor
  increasing := degree_mono d floor h1
  prepared := prep
  enough := (blueprint L m s d floor h1).affordable l _ (current_degree hd _ _ _) ha hp s size
    (probeSize d (degree d floor)) (probeDegree d (degree d floor)) guard _ hy
      (by
        rw [grid_card]
        exact lt_of_le_of_lt (Nat.add_le_add_left (fee_covers m P s d floor size) _) hg)
  requests := all_requests l ha M A hr hv hd _ hp _ s (degree_mono _ _ h1)

variable {I : Type} [Fintype I] [DecidableEq k] [DecidableEq I] [Infinite k]
    {f : I → WSlope.Test (Local s d) k} {store : Stored m s d (WScaling.Change.Rows f) k}

include hr hv hs in
theorem ready (hp : 0 < store.prec)
    (he : Evaluates (current (pencil M A).det p v.mu store.prec) (recall store).sample)
    (hg : (blueprint L m s d floor h1).firstCost guard + fee m store.prec s d floor size < g)
    (prep : ((installed h1 guard hy).mesh l (current (pencil M A).det p v.mu store.prec)
      (current_degree hd _ _ _) ha hp).Prepared s size) :
    Ready H (l.ramified (height s d floor)) d (depth s d floor) (Weighted.Capacity.limit s d floor)
      (scanWidth s d floor) (degree d floor) (current (pencil M A).det p v.mu store.prec) guard g
      (copies m store.prec (Weighted.Capacity.limit s d floor) d (depth s d floor)
        (units s d floor size))
      (maxSteps m store.prec (Weighted.Capacity.limit s d floor) d (depth s d floor)
        (units s d floor size) (height s d floor))
      (finalGoal f store) :=
  installReady (blueprint L m s d floor h1) guard hy
    (offerPooled l ha M A hr hv hd hs h1 guard hy store.prec hp hg prep) he hg

end ValueSearch.Pencil

end
