import UShortTrial

/-! # A uniform three-value rank certificate

The workspace holds a label and a scalar address at every coordinate.
A fresh array is tabulated after each replacement. Its lookups therefore
have bounded depth throughout the loop. One final elimination supplies
the minor at the compressed point. The returned certificate contains
only indices and integers.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

variable {I J K F : Type} [Ix I] [Ix J] [Ix K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

namespace Job

def copyPoint (w : I → Fin 3 × Slot) : Job (I → Fin 3 × Slot) :=
  tab fun i => pure (w i)

def shortForward (A : Matrix J K Slot) (B : I → Matrix J K Slot)
    (g : Fin 3 → Slot) (rank : ℕ) :
    (k i : ℕ) → i+k ≤ Ix.size I → (I → Fin 3 × Slot) → Job (I → Fin 3 × Slot)
  | 0, _, _, w => pure w
  | k+1, i, h, w => do
    let _ ← visit
    let j := Ix.equiv.symm ⟨i,by omega⟩
    let l ← coordinate A B (fun q => (w q).2) g rank j
    let next ← copyPoint (Function.update w j (l,g l))
    shortForward A B g rank k (i+1) (by omega) next

def shortCoords (A : Matrix J K Slot) (B : I → Matrix J K Slot)
    (x : I → Slot) (g : Fin 3 → Slot) (rank : ℕ)
    (k : ℕ) (h : k ≤ Ix.size I) : Job (I → Fin 3 × Slot) :=
  shortForward A B g rank k 0 (by omega) (fun i => (0,x i))

def shorten (A : Matrix J K Slot) (B : I → Matrix J K Slot)
    (x : I → Slot) (g : Fin 3 → Slot) (rank : ℕ) : Job (Certificate I J K) := do
  let w ← shortCoords A B x g rank (Ix.size I) le_rfl
  let e ← shortTest A B (fun i => (w i).2)
  return ⟨e.r,e.f,e.g,fun i => (w i).1⟩

def rankCert (N : ℕ) (A : Matrix J K Slot) (B : I → Matrix J K Slot)
    (g : Fin 3 → Slot) (solver : ScalarJob I) : Job (Certificate I J K) := do
  let ans ← rankLoop N A B solver
  shorten A B ans.point g ans.rank

end Job

namespace Checks

variable [Fintype I] [Fintype J] [Fintype K] [Field F] [Height F] [DecidableEq F]
    {s : Tape F} {N L Y S H T rank : ℕ} {A : Matrix J K Slot} {B : I → Matrix J K Slot}
    {M : Matrix J K F} {P : I → Matrix J K F} {x : I → Slot} {v : I → F}
    {g : Fin 3 → Slot} {t : Fin 3 → F} {solver : ScalarJob I}

omit [DecidableEq I] in
theorem copyPoint (s : Tape F) (w : I → Fin 3 × Slot) (hI : card I ≤ N) (H : ℕ) :
    Checks s (Job.copyPoint w) (Shrink.tableFee N) H (fun _ z => z = w) := by
  unfold Job.copyPoint
  apply Checks.mono (hc := Shrink.table_cost hI) (hh := le_rfl)
  refine (tab (P := fun i _ a => a = w i)
    (fun _ _ _ _ _ e => e) (fun _ _ _ => .done rfl)).map ?_
  exact fun _ _ _ all => funext all

theorem shortForward (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (hg : s.Vec g t L) (ig : Function.Injective t)
    (n : ℕ) (hn : n ≤ Ix.size I) (k i : ℕ) (h : i+k = n)
    (w : I → Fin 3 × Slot) (hw : s.Vec (fun j => (w j).2) v L)
    (labels : ∀ j, (Ix.equiv j).val < i → v j = t (w j).1)
    (hr : commRank (pencilMatrix M P) = rank ∧ (value M P v).rank = rank) :
    Checks s (Job.shortForward A B g rank k i (by omega) w) (k * Shrink.updateFee N) (hShort N L)
      (fun u q => ∃ y, u.Vec (fun j => (q j).2) y L ∧
        (∀ j, (Ix.equiv j).val < n → y j = t (q j).1) ∧ (value M P y).rank = rank) := by
  induction k generalizing s i v w with
  | zero =>
    rw [Job.shortForward]
    simp only [Nat.add_zero] at h
    subst i
    exact .done ⟨v,hw,labels,hr.2⟩
  | succ k ih =>
    rw [Job.shortForward,Nat.succ_mul]
    refine (visit s _).bind' (d := Shrink.coordFee N +
      (Shrink.tableFee N + k*Shrink.updateFee N)) (by unfold Shrink.updateFee; omega) le_rfl ?_
    intro u su _ _
    let j : I := Ix.equiv.symm ⟨i,by omega⟩
    refine (coordinate (a.use su) (fun i => (b i).use su) r hI hJ hK (hw.use su) (hg.use su)
      ig (rank := rank) hr j).bind' (d := Shrink.tableFee N + k*Shrink.updateFee N)
      le_rfl le_rfl ?_
    intro d ud l ok
    refine (copyPoint d _ hI _).bind' (d := k*Shrink.updateFee N) le_rfl le_rfl ?_
    rintro e de _ rfl
    have se := su.trans (ud.trans de)
    refine ih (v := Function.update v j (t l)) (a.use se) (fun i => (b i).use se)
      (hg.use se) (i+1) (by omega) _ ?_ ?_ ⟨hr.1,ok⟩
    · intro k'
      change e.Val (Function.update w j (l,g l) k').2 (Function.update v j (t l) k') L
      by_cases hkj : k' = j
      · subst k'
        simpa using (hg l).use se
      · simpa [hkj] using (hw k').use se
    · intro k' hk'
      change Function.update v j (t l) k' = t (Function.update w j (l,g l) k').1
      by_cases hkj : k' = j
      · subst k'
        simp
      · have ne : (Ix.equiv k').val ≠ i := by
          intro eq
          apply hkj
          exact (Ix.equiv.eq_symm_apply).mpr (Fin.ext eq)
        simpa only [Function.update_of_ne hkj] using labels k' (by omega)

theorem shortCoords (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (hx : s.Vec x v L) (hg : s.Vec g t L) (ig : Function.Injective t)
    (hr : commRank (pencilMatrix M P) = rank ∧ (value M P v).rank = rank)
    (k : ℕ) (h : k ≤ Ix.size I) :
    Checks s (Job.shortCoords A B x g rank k h) (k * Shrink.updateFee N) (hShort N L)
      (fun u w => ∃ y, u.Vec (fun j => (w j).2) y L ∧
        (∀ j, (Ix.equiv j).val < k → y j = t (w j).1) ∧ (value M P y).rank = rank) := by
  exact shortForward a b r hI hJ hK hg ig k h k 0 (Nat.zero_add _)
    (fun i => (0,x i)) hx (fun _ lt => (Nat.not_lt_zero _ lt).elim) hr

theorem shorten (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (hx : s.Vec x v L) (hg : s.Vec g t L) (ig : Function.Injective t)
    {rank : ℕ} (hr : commRank (pencilMatrix M P) = rank ∧ (value M P v).rank = rank) :
    Checks s (Job.shorten A B x g rank) (shortFee N) (hShort N L)
      (fun _ c => c.Valid M P t) := by
  unfold Job.shorten
  have sz : Ix.size I ≤ N := by rw [Ix.size_eq]; exact hI
  refine (shortCoords a b r hI hJ hK hx hg ig hr _ le_rfl).bind'
    (Shrink.total_cost sz) le_rfl ?_
  rintro u su w ⟨y,hy,labels,hit⟩
  have eq : y = t ∘ (fun i => (w i).1) := funext fun i => labels i (Ix.equiv i).isLt
  rw [eq] at hit
  refine (shortTest (a.use su) (fun i => (b i).use su) (hy.congr eq) hI hJ hK).bind'
    (d := 0) le_rfl le_rfl ?_
  rintro _ _ _ ⟨rnk,minor⟩
  exact .done ⟨hr.1.trans (hit.symm.trans rnk),rnk,minor⟩

/-- Rank improvement and coordinate compression use one controller.
The scalar solver is the only parameter beyond the shape and input slots. -/
theorem rankCert [Infinite F] (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2) (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (hg : s.Vec g t T) (ig : Function.Injective t)
    (solve : ScalarChecks s solver (entryHt N L Y) Y S H) :
    Checks s (Job.rankCert N A B g solver) (rankFee N (card J) (card K) S + shortFee N)
      (hRank N L Y H + hShort N (L + T + pointHt N Y))
      (fun _ c => c.Valid M P t) := by
  unfold Job.rankCert
  refine (rankLoop a b r hI hJ hK solve).bind' (d := shortFee N) le_rfl
    (Nat.le_add_right _ _) ?_
  rintro u su ans ⟨y,hy,hr,hit,_⟩
  let D := L + T + pointHt N Y
  have dl : L ≤ D := by unfold D; omega
  have dt : T ≤ D := by unfold D; omega
  have dy : pointHt N Y ≤ D := by unfold D; omega
  exact (shorten ((a.use su).mono dl) (fun i => ((b i).use su).mono dl)
    r hI hJ hK (hy.mono dy) ((hg.use su).mono dt) ig (rank := ans.rank)
    ⟨hr,hit⟩).mono le_rfl (Nat.le_add_left _ _)

end Checks
end SymbolicRank.Uniform
