import Rank2.Large.Order
import Rank2.Large.Pass
import Rank2.Large.FlowArray
import Rank2.Large.PutMask

/-! Extracting the approximate primal and dual certificates. Candidate
bands are counted by explicit Boolean sums. The selected masks are
materialized before proceeding. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Cache Keys
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n N d t η : ℕ} {W : Wire}
  {A : Matrix I E K} {X : Matrix (Slot n I) E K}
  {S : Finset E} {l : E → ℕ} {o : Owner n I E}

def collected (p : E → Code W Flag) : Flow W W (Finset E) :=
  (collectAll p).map List.toFinset

omit [Online.Numbered E] in
theorem collected_spec {p : E → Code W Flag} {h : K → ℕ} {u : W K} {w b : ℕ}
    (hp : ∀ x, Tests (p x) h u (x ∈ S) w b) :
    Holds (collected p) h u u S (Fintype.card E*(w+2)) b := by
  have ht := (collectAll_spec hp).map List.toFinset
  rw [orderedPart_finset] at ht
  exact ht

def layerBit (l : E → ℕ) (i : ℕ) (x : E) : Code (PutMask.Map E) Flag :=
  Tests.both (.atIdx .arg x) (.le (.number (l x)) (.number i))

omit [Online.Address E] [Online.Numbered E] in
theorem layerBit_spec (h : K → ℕ) (S : Finset E)
    (l : E → ℕ) (i : ℕ) (x : E) :
    Tests (layerBit l i x) h (PutMask.bits S) (x ∈ layer S l i) 7 0 := by
  have hm : Run.Meets ((Code.arg : Code (PutMask.Map E) _).run h (PutMask.bits S))
      (PutMask.bits S) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ((PutMask.read_ok hm x).and (Tests.num (l x) i h _)).iff (by simp [layer])

def bandCode (l : E → ℕ) (η i : ℕ) : Code (PutMask.Map E) Flag :=
  .le (countAll fun x => Tests.both (layerBit l (i+1) x) (Tests.neg (layerBit l i x)))
    (.number η)

omit [Online.Numbered E] in
theorem bandCode_spec (h : K → ℕ) (S : Finset E)
    (l : E → ℕ) (η i : ℕ) :
    Tests (bandCode l η i) h (PutMask.bits S) (band S l i ≤ η) (21 * Fintype.card E + 3) 0 := by
  have hc := countAll_meets (fun x => (layerBit_spec h S l (i+1) x).and
    (layerBit_spec h S l i x).not)
  have he : univ.filter (fun x => x ∈ layer S l (i+1) ∧ x ∉ layer S l i) =
      layer S l (i+1) \ layer S l i := by ext; simp
  rw [he] at hc
  exact (Tests.le hc (number_spec (W := PutMask.Map E) h (PutMask.bits S) η)).weaken (by omega) le_rfl

abbrev Masks (n : ℕ) (E : Type) := (Fin n → Finset E) × Finset E

def owned (o : Owner n I E) (c : Fin n) : Flow W W (Finset E) :=
  collected fun x => anyAll (fun j => eqCode (.number (Online.Numbered.serial (o (c,j)))) (.number (Online.Numbered.serial (some x))))

def emit (l : E → ℕ) (i : ℕ) (o : Owner n I E) :
    Flow (PutMask.Map E) (PutMask.Map E) (Masks n E) :=
  (collected (layerBit l i)).bind fun B =>
    (everyAll (owned o) (fun _ => ∅)).map (·,B)

def emitCost (n a e : ℕ) := e*9 + n*(e*(a*10+3)+2)
def pickCost (n a e t : ℕ) := e*6 + (t*(21*e+4) + emitCost n a e)

omit [DecidableEq I] in
theorem emit_spec (h : K → ℕ) (S : Finset E) (l : E → ℕ)
    (i : ℕ) (o : Owner n I E) :
    Holds (emit l i o) h (PutMask.bits S) (PutMask.bits S) (sets o,layer S l i)
      (emitCost n (Fintype.card I) (Fintype.card E)) 0 := by
  let u := PutMask.bits S
  have hx := collected_spec (layerBit_spec h S l i)
  have hy (c : Fin n) : Holds (owned (W := PutMask.Map E) o c) h u u (sets o c)
      (Fintype.card E*(Fintype.card I*10+3)) 0 :=
    collected_spec fun x =>
      (anyAll_spec (fun j => (eqCode_spec (number_spec (W := PutMask.Map E) h u (Online.Numbered.serial (o (c,j))))
        (number_spec (W := PutMask.Map E) h u (Online.Numbered.serial (some x)))).iff (Online.Numbered.serial_eq _ _))).iff mem_sets.symm
  obtain ⟨r,hr,hw⟩ := everyAll_spec (P := fun c D => D = sets o c)
    (fun c => ⟨_,rfl,hy c⟩) (fun _ => ∅)
  rw [funext hr,Fintype.card_fin] at hw
  unfold emit emitCost
  have hh := hx.bind (f := fun B => (everyAll (owned o) (fun _ => ∅)).map (·,B))
    (hw.map (·,layer S l i))
  exact hh.weaken (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (by decide : 1 ≤ 2) _)) _) le_rfl

def pick (S : Finset E) (l : E → ℕ) (o : Owner n I E) (t η : ℕ) :
    Flow W W (Masks n E) :=
  ((scanAll fun i : Fin t => bandCode l η i.val).bind fun it =>
    let i := it.elim 0 (fun j => j.val)
    emit l i o).runOn (PutMask.buildSet S)

theorem pick_spec (h : K → ℕ) (u : W K) (hr : Roots A S o X l d)
    (ht : 0 < t) (hd : t < d) (hη : S.card ≤ t * η) :
    ∃ B, Near (cols A) S η (sets o) B ∧ Holds (pick S l o t η) h u u (sets o,B)
      (pickCost n (Fintype.card I) (Fintype.card E) t) 0 := by
  obtain ⟨r,ha,hw⟩ := scanAll_spec (fun i : Fin t => bandCode_spec h S l η i.val)
  rw [Fintype.card_fin] at hw
  cases r with
  | none =>
    obtain ⟨i,hi,hb⟩ := some_band ht S l
    exact (ha ⟨i,hi⟩ (Nat.le_of_mul_le_mul_left (hb.trans hη) ht)).elim
  | some i =>
    exact ⟨_,hr.near (i := i.val) (by omega) ha,
      Holds.runOn (Holds.bind hw (emit_spec h S l i.val o)) (PutMask.buildSet_ok S h u)⟩

end Rank2.Large.Paint
