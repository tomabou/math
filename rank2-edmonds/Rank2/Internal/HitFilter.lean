import Rank2.Minimum.Least

/-! Explicit intersection with the dead coordinates. Scan only the
old support, and inspect both weights for each visited coordinate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Sweep
open Matrix Transfer Pencil Reach Run Polynomial Code Finset History Large Large.Flow
open Internal (Cost Mid)
variable {m k h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {x y : Fin m → K} {B : Mid m K} {i : Fin m} {g : Gauge K} {l : Log m K}
  {S U : Area m} {θ φ : Line m → Bool}

def boardWeights (m : ℕ) : Code (Board m) (Flat.Weights m) :=
  .seq (.seq .snd .fst) (.seq .snd .snd)

def bothZero (i : Fin m) : Code (Board m) Flag :=
  Large.Tests.both (.isZero (.atIdx (boardWeights m) (i,0)))
    (.isZero (.atIdx (boardWeights m) (i,1)))

theorem bothZero_ok (hv : l.flat.Valid) (hw : ∀ i, height g (l.flat.wt i) ≤ h)
    (B : Mid m K) (x y : Fin m → K) (i : Fin m) :
    Large.Tests (bothZero i) (height g) (board l B x y l.flat.wt)
      (i ∈ l.flat.toRoute.dead) 8 h := by
  have hp : Cost g (boardWeights m) (board l B x y l.flat.wt) l.flat.wt 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hw⟩
  have hz (a : Fin 2) := Large.Tests.zero (hp.get (i,a)).run
  exact (((hz 0).and (hz 1)).iff (by simp [Fin.forall_fin_two,←hv.nz])).weaken
    le_rfl (by omega)

def strip : List (Fin m) → Flow (Board m) (Board m) (List (Fin m))
  | [] => ret []
  | i::r =>
    let p := strip r
    test (bothZero i) (p.map (List.cons i)) p

def silentPart (l : Log m K) (L : List (Fin m)) :=
  L.filter fun i => decide (i ∈ l.flat.toRoute.dead)

omit [Field K] [DecidableEq K] in
@[simp] theorem silent_mem (L : List (Fin m)) (i : Fin m) :
    i ∈ silentPart l L ↔ i ∈ L ∧ i ∈ l.flat.toRoute.dead := by
  simp [silentPart]

theorem strip_ok (hv : l.flat.Valid) (hw : ∀ i, height g (l.flat.wt i) ≤ h)
    (B : Mid m K) (x y : Fin m → K) (L : List (Fin m)) :
    Holds (strip L) (height g) (board l B x y l.flat.wt) (board l B x y l.flat.wt)
      (silentPart l L) (9*L.length) h := by
  induction L with
  | nil => exact (ret_spec ..).weaken (Nat.zero_le _) (Nat.zero_le _)
  | cons i L ih =>
    have hi := bothZero_ok hv hw B x y i
    rw [strip,silentPart,List.filter_cons,List.length_cons,Nat.mul_succ]
    by_cases he : i ∈ l.flat.toRoute.dead
    · rw [ite_eq_left (decide_eq_true he)]
      exact (test_yes (hi.yes he) (ih.map (List.cons i))).weaken (by omega) (by omega)
    rw [ite_eq_right (by simp [he])]
    exact (test_no (hi.no he) ih).weaken (by omega) (by omega)

end Rank2.Local.Sweep
