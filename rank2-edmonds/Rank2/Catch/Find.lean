import Rank2.Internal.PeelBudget

/-!
# Detecting a failed stored equation

From a nonzero entry at a forced-zero position, construct the matching
and walk, isolate a failing interval and bisect it. Every search and
table operation runs in the ordinary instruction set. The cost is
linear in the ledger size plus logarithmically many calls to the
entry evaluator.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase
open History Internal Large Large.Flow
variable {m n k w h h' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {l : Log m K} {g : Gauge K} {W : Wire} {x₀ : W K}
  {raw : Code W (Flat.Weights m)} {val : Line m → Code W Scalar}
  {v : Line m → K} {e : Line m}

namespace Paid

def search (val : Line m → Code W Scalar) (e : Line m) (p : ℕ) :
    Flow (Bench W m) (Bench W m) (Line m) :=
  (equal val e 0 p).bind fun ok =>
    if ok then bisect val e (depth m) p (2*m-p) else bisect val e (depth m) 0 p

theorem search_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (hv : ∀ i, Cost g (val i) x₀ (v i) w h) (he : e ∉ l.flat.live) (hf : v e ≠ 0) :
    result g (bench x₀ l e) l v ((depth m+1)*testW m w+104*m+6*depth m)
      (testH m h) (search val e (tail l.page e)) := by
  have h₁ := bounded l.page e
  have h₂ := wide m
  have hu := equal_ok hl hr hv he (k:=0) (n:=tail l.page e) (by omega)
  by_cases ht : Checks l v (jump l.page e 0) (tail l.page e)
  · have hh := find_failure hl hf ht
    rw [check_iff.mpr ht] at hu
    obtain ⟨r,hb,hq⟩ := bisect_ok hl hr hv (depth m) he hh h₁ (by omega)
    exact ⟨_,hb,(hu.bind hq).weaken (by rw [Nat.succ_mul (depth m)];omega) (by omega)⟩
  rw [Bool.eq_false_iff.mpr (mt check_iff.mp ht)] at hu
  obtain ⟨r,hb,hq⟩ := bisect_ok hl hr hv (depth m) he ht (by omega) (by omega)
  exact ⟨_,hb,(hu.bind hq).weaken (by rw [Nat.succ_mul (depth m)];omega) (by omega)⟩

def walk (val : Line m → Code W Scalar) (e : Line m) :
    Flow (Bench W m) (Bench W m) (Line m) :=
  (Peel.Dispatch.lookup cut (depth m) 0).bind (search val e)

theorem walk_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (hv : ∀ i, Cost g (val i) x₀ (v i) w h) (he : e ∉ l.flat.live) (hf : v e ≠ 0) :
    result g (bench x₀ l e) l v (walkW m w) (testH m h) (walk val e) := by
  have hb := (clock l.page e).1
  have hu := Peel.Dispatch.lookup_ok (cut_ok hl x₀ e) (Nat.zero_le _) (d:=depth m)
    (by have := wide m;omega)
  obtain ⟨r,hr,hq⟩ := search_ok hl hr hv he hf
  exact ⟨_,hr,(hu.bind hq).weaken (by unfold walkW;omega) (by omega)⟩

end Paid
open Paid

def detect (raw : Code W (Flat.Weights m)) (val : Line m → Code W Scalar)
    (u : Cover m) (e : Line m) : Flow W W (Line m) :=
  (walk val e).runOn (.pair .arg (load raw u e))

theorem detect_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (hv : ∀ i, Cost g (val i) x₀ (v i) w h)
    (he : e ∉ l.flat.live) (hf : v e ≠ 0) :
    ∃ r o, l.recs r = some o ∧ ¬ (o.ends.eqn (l.raw r)).Holds v ∧
      Holds (detect raw val l.page e) (height g) x₀ x₀ r (seekW m w) (testH m h) := by
  have ha : Run.Meets ((Code.arg : Code W W).run (height g) x₀) x₀ 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hx := Code.pair_meets ha (load_ok hl hr e).run
  obtain ⟨r,⟨o,ho,hb⟩,hq⟩ := walk_ok hl hr hv he hf
  exact ⟨r,o,ho,hb,(hq.runOn hx).weaken (by rw [Nat.zero_add];exact budget ..)
    (by unfold testH;omega)⟩

end Rank2.Local.Chase
