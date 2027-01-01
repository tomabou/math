import URank
import ShortPoint

/-! # Testing one coordinate against the three allowed values

A trial evaluates the original matrix and compares the computed rank
with the target. The comparison is between controller integers. The
test for a nonzero minor is carried out entirely by elimination.
-/

set_option autoImplicit false
open Fintype
namespace SymbolicRank.Uniform

variable {I J K F : Type} [Ix I] [Ix J] [Ix K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]

namespace Job

def shortTest (A : Matrix J K Slot) (B : I → Matrix J K Slot) (x : I → Slot) :
    Job (ElimResult J K) := do
  let m ← eval A B x
  elim m

def shortTrial (A : Matrix J K Slot) (B : I → Matrix J K Slot) (x : I → Slot)
    (g : Fin 3 → Slot) (rank : ℕ) (i : I) (k : Fin 3) : Job (Option (Fin 3)) := do
  let e ← shortTest A B (Function.update x i (g k))
  let _ ← visit
  return if e.r = rank then some k else none

def coordinate (A : Matrix J K Slot) (B : I → Matrix J K Slot) (x : I → Slot)
    (g : Fin 3 → Slot) (rank : ℕ) (i : I) : Job (Fin 3) := do
  let found ← scan (shortTrial A B x g rank i)
  return found.getD 0

end Job

variable [Field F] [Height F] [DecidableEq F]
    {s : Tape F} {N L rank : ℕ} {A : Matrix J K Slot} {B : I → Matrix J K Slot}
    {M : Matrix J K F} {P : I → Matrix J K F} {x : I → Slot} {v : I → F}
    {g : Fin 3 → Slot} {t : Fin 3 → F}

omit [Ix I] [DecidableEq F] in
theorem Tape.Vec.replace (hx : s.Vec x v L) (hg : s.Vec g t L) (i : I) (k : Fin 3) :
    s.Vec (Function.update x i (g k)) (Function.update v i (t k)) L := by
  intro j
  by_cases ji : j = i
  · subst j
    simpa using hg k
  · simpa [ji] using hx j

namespace Checks
variable [Fintype I] [Fintype J] [Fintype K]

omit [DecidableEq I] in
theorem shortTest (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (hx : s.Vec x v L) (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N) :
    Checks s (Job.shortTest A B x) (Shrink.testFee N) (hShort N L)
      (fun _ e => (value M P v).rank = e.r ∧
        ((value M P v).submatrix e.f e.g).det ≠ 0) := by
  unfold Job.shortTest
  refine (eval a b hx hI hJ hK).bind' (d := elimFee N) le_rfl (Short.eval_height N L) ?_
  intro u _ _ m
  refine ((elim m hJ hK).mono le_rfl (Short.elim_height N L)).map ?_
  rintro _ _ _ ⟨_,_,ok,_,rnk⟩
  exact ⟨rnk,ok.minor_ne⟩

theorem shortTrial (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (hx : s.Vec x v L) (hg : s.Vec g t L) (rank : ℕ) (i : I) (k : Fin 3) :
    Checks s (Job.shortTrial A B x g rank i k) (Shrink.testFee N + 4) (hShort N L)
      (fun _ ans => match ans with
        | some j => (value M P (Function.update v i (t j))).rank = rank
        | none => (value M P (Function.update v i (t k))).rank ≠ rank) := by
  unfold Job.shortTrial
  refine (shortTest a b (hx.replace hg i k) hI hJ hK).bind' (d := 4) le_rfl le_rfl ?_
  rintro u _ e ⟨rnk,_⟩
  refine (visit u _).bind' (d := 0) le_rfl le_rfl ?_
  intro _ _ _ _
  refine .done ?_
  by_cases eq : e.r = rank
  · rw [if_pos eq]
    exact rnk.trans eq
  · rw [if_neg eq]
    exact fun hit => eq (rnk.symm.trans hit)

theorem coordinate (a : s.Mat A M L) (b : ∀ i, s.Mat (B i) (P i) L)
    (r : ∀ i, (P i).rank ≤ 2)
    (hI : card I ≤ N) (hJ : card J ≤ N) (hK : card K ≤ N)
    (hx : s.Vec x v L) (hg : s.Vec g t L) (ig : Function.Injective t)
    (hr : commRank (pencilMatrix M P) = rank ∧ (value M P v).rank = rank) (i : I) :
    Checks s (Job.coordinate A B x g rank i) (Shrink.coordFee N) (hShort N L)
      (fun _ k => (value M P (Function.update v i (t k))).rank = rank) := by
  unfold Job.coordinate
  let hit := fun k => (value M P (Function.update v i (t k))).rank = rank
  refine (scan (s := s) (I := Fin 3) (α := Fin 3) (c := Shrink.testFee N + 4)
    (H := hShort N L) (P := fun _ k => hit k) (fail := fun k => ¬ hit k) ?_).bind'
    (d := 0) (by rw [card_fin]; exact le_rfl) le_rfl ?_
  · intro k u su
    refine (shortTrial (a.use su) (fun j => (b j).use su) hI hJ hK
      (hx.use su) (hg.use su) rank i k).map ?_
    rintro _ _ (_|_) e <;> exact e
  · rintro _ _ (_|k) e
    · obtain ⟨j,ok⟩ := Short.coordinate_exists M P v i (r i) t ig hr.1 hr.2
      exact (e j ok).elim
    · exact .done e

end Checks
end SymbolicRank.Uniform
