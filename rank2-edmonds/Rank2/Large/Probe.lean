import Rank2.Large.Order
import Rank2.Large.PutMask
import Rank2.Large.Trail
import Rank2.Large.Test

/-! One search probe: test an entire column of the stacked coordinates
for a nonzero tight entry with an open destination. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

open Run Flow
variable {E I K : Type} [Field K] [DecidableEq K] [DecidableEq E] [Fintype I] [Online.Address I]
  {n : ℕ} {W : Wire} {u : W K} {h : K → ℕ} {w H : ℕ}
  {o : Owner n I E} {X : Matrix (Slot n I) E K}
  {D : Finset E} {l : E → ℕ} {p : Slot n I → ℕ}

abbrev Probe (W : Wire) (n : ℕ) (I E : Type) := Slot n I → E → Code W Scalar

def Probes (r : Probe W n I E) (h : K → ℕ) (u : W K) (X : Matrix (Slot n I) E K)
    (w H : ℕ) := ∀ j x, Meets ((r j x).run h u) (X j x) w H

variable {r : Probe W n I E}

def eqCode (a b : Code W Index) := Tests.both (.le a b) (.le b a)

theorem eqCode_spec {a b : Code W Index} {i j w₁ w₂ : ℕ}
    (ha : Meets (a.run h u) i w₁ 0) (hb : Meets (b.run h u) j w₂ 0) :
    Tests (eqCode a b) h u (i = j) (2*w₁ + 2*w₂ + 4) 0 :=
  (((Tests.le ha hb).and (Tests.le hb ha)).iff le_antisymm_iff.symm).weaken
    (by omega) le_rfl

theorem number_spec (h : K → ℕ) (u : W K) (i : ℕ) :
    Meets ((Code.number i).run h u) i 1 0 := ⟨rfl,le_rfl,le_rfl⟩

theorem bump_spec (h : K → ℕ) (u : W K) (i : ℕ) :
    Meets ((Code.plus (.number i) (.number 1)).run h u) (i+1) 3 0 := ⟨rfl,le_rfl,le_rfl⟩

variable [Fintype E] [Online.Address E]

abbrev TestDesk (W : Wire) (E : Type) := Both W (PutMask.Map E)

def openCode (l : E → ℕ) (p : Slot n I → ℕ) (o : Owner n I E)
    (j : Slot n I) : Code (TestDesk W E) Flag :=
  match o j with
  | none => .flag true
  | some y => Tests.both (eqCode (.number (l y)) (.number (p j))) (Tests.neg (.atIdx .snd y))

omit [Fintype I] [Online.Address I] [Online.Address E] in
theorem openCode_spec (h : K → ℕ) (u : W K) (l : E → ℕ) (p : Slot n I → ℕ)
    (D : Finset E) (o : Owner n I E) (j : Slot n I) :
    Tests (openCode (W := W) l p o j) h (u,PutMask.bits D) (Open l p D o j) 14 0 := by
  unfold openCode Open
  cases o j with
  | none => exact ⟨true,by simp,⟨rfl,show 1 ≤ 14 by decide,le_rfl⟩⟩
  | some y =>
    have hv : Meets ((Code.snd : Code (TestDesk W E) _).run h (u,PutMask.bits D))
        (PutMask.bits D) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact (eqCode_spec (number_spec (W := TestDesk W E) h _ _) (number_spec h _ _)).and
      (PutMask.read_ok hv y).not

def edgeCode (l : E → ℕ) (p : Slot n I → ℕ) (o : Owner n I E)
    (r : Probe W n I E) (x : E) (j : Slot n I) : Code (TestDesk W E) Flag :=
  Tests.both (eqCode (.number (p j)) (.plus (.number (l x)) (.number 1)))
    (Tests.both (Tests.neg (.isZero (.seq .fst (r j x)))) (openCode l p o j))

omit [Fintype I] [Online.Address I] [Online.Address E] in
theorem edgeCode_spec (hr : Probes r h u X w H) (l : E → ℕ) (p : Slot n I → ℕ)
    (D : Finset E) (o : Owner n I E) (x : E) (j : Slot n I) :
    Tests (edgeCode l p o r x j) h (u,PutMask.bits D) (Edge l p D o X x j) (w+33) H := by
  have hv : Meets ((Code.fst : Code (TestDesk W E) _).run h (u,PutMask.bits D))
      u 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu := (eqCode_spec (number_spec (W := TestDesk W E) h (u,PutMask.bits D) (p j))
      (bump_spec h _ (l x))).and
    ((Tests.zero (Code.seq_meets hv (hr j x))).not.and (openCode_spec h u l p D o j))
  refine (hu.iff ?_).weaken (by omega) (by omega)
  exact ⟨fun a => ⟨a.1,a.2.1,a.2.2⟩,fun a => ⟨a.tight,a.nz,a.dest⟩⟩

def probeCost (a w : ℕ) := a*(w+40)

def edges (l : E → ℕ) (p : Slot n I → ℕ) (D : Finset E) (o : Owner n I E)
    (r : Probe W n I E) (x : E) : Flow W W (Option (Slot n I)) :=
  (scanAll (edgeCode l p o r x)).runOn (.pair .arg (PutMask.buildSet D))

def footprint (n : ℕ) (I E : Type) [Fintype I] [Fintype E] :=
  max (Fintype.card (Slot n I)) (Fintype.card E)

theorem edge_scan (hr : Probes r h u X w H) (l : E → ℕ) (p : Slot n I → ℕ)
    (D : Finset E) (o : Owner n I E) (x : E) :
    ∃ j, Hit (Edge l p D o X x) j ∧
      Holds (edges l p D o r x) h u u j (probeCost (footprint n I E) w) H := by
  obtain ⟨j,hj,hm⟩ := scanAll_spec (edgeCode_spec hr l p D o x)
  have ht : Meets ((Code.arg : Code W _).run h u) u 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨j,hj,(hm.runOn (Code.pair_meets ht (PutMask.buildSet_ok D h u))).weaken ?_ (by omega)⟩
  unfold probeCost footprint
  rw [zero_add,show w+40=6+(w+33+1) by omega,Nat.mul_add _ 6]
  exact Nat.add_le_add (Nat.mul_le_mul_right 6 (le_max_right ..))
    (Nat.mul_le_mul_right _ (le_max_left ..))

end Rank2.Large.Paint
