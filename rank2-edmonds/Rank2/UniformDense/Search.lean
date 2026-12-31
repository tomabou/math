import Rank2.UniformDense.Cell

/-! Two nested short-circuit loops. A successful scan returns the
actual pair of addresses for the next stage, not a control label. -/
set_option autoImplicit false
namespace Rank2.UniformDense
variable {α β : Type} {w w' b b' n k r : ℕ}
open Audit.Dense
variable {K : Type} [Field K] {g : Gauge K} {m p : ℕ}
variable {a a' : Reader K n p} {A : Block n p K} {h h' : K → ℕ}
variable [DecidableEq K]

/-- Pay a zero literal, a comparison and branch, then a tag and
either an empty return or the two indices and a pair handle. -/
def candidate (h : K → ℕ) (a : Reader K n p) (i : Fin n) (j : Fin p) : Run (Corner n p) :=
  pass (a i j) fun x =>
    if x = 0 then .step none (1+2+2) (h 0)
    else .step (some (i,j)) (1+2+1+3) (h 0)

def search (h : K → ℕ) (a : Reader K n p) : Run (Corner n p) :=
  look fun i => look (candidate h a i)

def searchW (n p w : ℕ) := lookW n (lookW p (w+11))

theorem Reads.candidate_ok (ha : Reads g a A w b) (i : Fin n) (j : Fin p) :
    Post (candidate (height g) a i j) (w+11) (b+2)
      (Saw (fun z => A z.1 z.2 ≠ 0) (A i j = 0)) := by
  unfold candidate
  apply Post.mono (w:=w+4+7) (b:=max b 2) _ (by omega) (by omega)
  apply (ha.entry i j).pass
  rintro _ rfl
  split
  next e => exact ⟨e,by change 5 ≤ 7;decide,height_zero g⟩
  next e => exact ⟨e,le_rfl,height_zero g⟩

theorem Reads.search_ok (ha : Reads g a A w b) :
    Post (search (height g) a) (searchW n p w) (b+2) (Found A) := by
  have ht := look_ok (fun i => look_ok (fun j => ha.candidate_ok i j))
  apply ht.imp
  rintro (_|z) hz
  · exact fun t h => h (hz t.1 t.2)
  exact hz

theorem search_same (ha : ∀ i j, Same (a i j) (a' i j)) :
    Same (search h a) (search h' a') := by
  unfold search
  apply look_same
  intro i
  apply look_same
  intro j
  unfold candidate
  apply (ha i j).pass
  intro x
  split <;> exact ⟨rfl,rfl⟩

end Rank2.UniformDense
