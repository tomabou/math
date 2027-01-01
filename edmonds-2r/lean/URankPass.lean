import UFactor
import URankBounds
import RankBounds
import RankStep

/-! # One pass of the uniform rank loop

The solver sees only address arrays for one scalar network at a time.
It returns either a vector of displacement slots or a negative answer.
The pass stops at the first displacement. If every test fails, the
pivot rows and columns and the current point are already optimal.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

abbrev ScalarJob (I : Type) := Network I → Job (Option (I → Slot))

structure RankAnswer (I J K : Type) where
  rank : ℕ
  rows : Fin rank → J
  cols : Fin rank → K
  point : I → Slot

variable {I J K F : Type}

namespace Job
variable [Ix I] [Ix J] [Ix K]

def firstEntry (nets : J → K → Network I) (solver : ScalarJob I) :
    Job (Option (I → Slot)) :=
  scan fun ij : J × K => solver (nets ij.1 ij.2)

def rankPass [DecidableEq J] [DecidableEq K]
    (A : Matrix J K Slot) (B : I → Matrix J K Slot) (w : UpdateSlots I J K)
    (x : I → Slot) (solver : ScalarJob I) : Job (RankAnswer I J K ⊕ (I → Slot)) := do
  let M ← eval A B x
  let e ← elim M
  let nets ← entries w M e.inv
  let ans ← firstEntry nets solver
  match ans with
  | none => return .inl ⟨e.r,e.f,e.g,x⟩
  | some z => return .inr z

end Job

variable [Field F] [Height F] [DecidableEq F] [DecidableEq I]
    {s t : Tape F} {N L Y S H T : ℕ} {solver : ScalarJob I}

/-- The scalar solver's guarantee can be applied after any extension
of the original tape. This includes extensions by earlier solver calls. -/
abbrev ScalarChecks (s : Tape F) (solver : ScalarJob I) (b Y S H : ℕ) :=
  ∀ u, s ≤ u → ∀ (r : Network I) (p : SymbolicRank.Net I F), u.Net r p b →
    Checks u (solver r) S H (fun w ans => match ans with
      | none => ¬ p.N (fun _ => True)
      | some z => ∃ y, w.Vec z y Y ∧ p.ScalarTest y)

theorem ScalarChecks.use (solve : ScalarChecks s solver T Y S H) (st : s ≤ t) :
    ScalarChecks t solver T Y S H := fun u tu => solve u (st.trans tu)

variable [Ix J] [Ix K] [Fintype J] [Fintype K]

theorem Checks.firstEntry {nets : J → K → Network I} {p : J → K → Net I F}
    (a : ∀ i j, s.Net (nets i j) (p i j) T) (solve : ScalarChecks s solver T Y S H) :
    Checks s (Job.firstEntry nets solver) (Raise.scanFee (card J) (card K) S) H
      (fun t ans => match ans with
        | some z => ∃ i j y, t.Vec z y Y ∧ (p i j).ScalarTest y
        | none => ∀ ij : J × K, ¬ (p ij.1 ij.2).N (fun _ => True)) := by
  unfold Job.firstEntry Raise.scanFee
  rw [← card_prod]
  refine (Checks.scan (I := J × K) (c := S) (H := H)
    (P := fun t z => ∃ i j y, t.Vec z y Y ∧ (p i j).ScalarTest y)
    (fail := fun ij => ¬ (p ij.1 ij.2).N (fun _ => True)) ?_).map ?_
  · intro ij u su
    refine (solve u su _ _ ((a ij.1 ij.2).use su)).map ?_
    rintro t _ (_|z) res
    · exact res
    · exact ⟨ij.1,ij.2,res⟩
  · rintro _ _ (_|_) h <;> exact h

variable [Fintype I] [Ix I] [DecidableEq J] [DecidableEq K] [Infinite F]
    {A : Matrix J K Slot} {B : I → Matrix J K Slot}
    {M : Matrix J K F} {P : I → Matrix J K F}
    {x : I → Slot} {v : I → F} {w : UpdateSlots I J K} {u : MatUpdate I J K F}

abbrev RankPost (M : Matrix J K F) (P : I → Matrix J K F) (b : ℕ)
    (t : Tape F) (ans : RankAnswer I J K) :=
  ∃ y, t.Vec ans.point y b ∧
    commRank (pencilMatrix M P) = ans.rank ∧ (value M P y).rank = ans.rank ∧
      ((value M P y).submatrix ans.rows ans.cols).det ≠ 0

open RankLoop

theorem Checks.rankPass (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (hs : s.Upd w u (hFactor N L)) (fac : Factors u (fun i => Matrix.toLin' (P i)))
    (hx : s.Vec x v (pointHt N Y))
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (solve : ScalarChecks s solver (entryHt N L Y) Y S H) :
    Checks s (Job.rankPass A B w x solver) (Raise.passFee N (card J) (card K) S) (hRank N L Y H)
      (fun t ans => match ans with
        | .inl cert => RankPost M P (pointHt N Y) t cert
        | .inr z => ∃ y, t.Vec z y Y ∧ (value M P v).rank < (value M P (v+y)).rank) := by
  have av := a.mono (Nat.le_add_right L (pointHt N Y))
  have bv := fun i => (b i).mono (Nat.le_add_right L (pointHt N Y))
  have xv := hx.mono (Nat.le_add_left _ L)
  unfold Job.rankPass
  refine (eval av bv xv hI hJ hK).bind'
    (d := elimFee N + (entryFee N + Raise.scanFee (card J) (card K) S)) le_rfl (value_le N L Y H) ?_
  intro t st m hm
  refine (elim hm hJ hK).bind' (d := entryFee N + Raise.scanFee (card J) (card K) S)
    le_rfl (elim_le N L Y H) ?_
  rintro q tq e ⟨G,hG,valid,piv,rnk⟩
  have sq := st.trans tq
  have eq := (hs.use sq).mono (show hFactor N L ≤ arraysHt N L Y by unfold arraysHt; omega)
  have ma := (hm.use tq).mono (show valueHt N L Y ≤ arraysHt N L Y by unfold arraysHt; omega)
  have ga := hG.mono
    (show hElim N (valueHt N L Y) ≤ arraysHt N L Y by unfold arraysHt; omega)
  refine (entries eq ma ga hI hJ hK).bind' (d := Raise.scanFee (card J) (card K) S)
    le_rfl (entry_le N L Y H) ?_
  intro d qd _ nets
  have sd := sq.trans qd
  refine (firstEntry nets (solve.use sd)).bind' (d := 0) le_rfl (solver_le N L Y H) ?_
  rintro f df (_|z) answer
  · exact .done ⟨v,hx.use (sd.trans df),
      (maximal fac piv (fun i j => answer (i,j))).trans rnk,rnk,valid.minor_ne⟩
  · obtain ⟨i,j,y,hy,hit⟩ := answer
    exact .done ⟨y,hy,improve fac piv hit⟩

end SymbolicRank.Uniform
