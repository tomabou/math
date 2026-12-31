import Rank2.Catch.Product

/-!
# Interval queries with charged endpoint dispatch

Only the two ends need a static label for the coefficient evaluator.
All intermediate equation and coefficient reads stay dynamic.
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

theorem wide (m : ℕ) : 2*m ≤ 2^depth m :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

def label (e : Line m) (p : Code W (Peel.Machine.Vertex (2*m))) :
    Flow W W (Line m) :=
  (Peel.Dispatch.index (encode m e) (depth m) p).map (encode m).symm

theorem label_ok {i : Line m} {p : Code W (Peel.Machine.Vertex (2*m))}
    (e : Line m) (hp : Cost g p x₀ (encode m i) 2 0) :
    Holds (label e p) (height g) x₀ x₀ i (6*depth m) 0 := by
  have ht := (Peel.Dispatch.index_ok (encode m e) hp (wide m)).map (encode m).symm
  rw [Equiv.symm_apply_apply,Nat.mul_comm (depth m)] at ht
  exact ht

def span (val : Line m → Code W Scalar) (k n : ℕ) (i j : Line m) :
    Code (Bench W m) Flag :=
  .isZero (.sub (.seq .fst (val i)) (.mul (product k n) (.seq .fst (val j))))

def equal (val : Line m → Code W Scalar) (e : Line m) (k n : ℕ) :
    Flow (Bench W m) (Bench W m) Bool :=
  (label e (vertex k)).bind fun i =>
  (label e (vertex (k+n))).bind fun j =>
  test (span val k n i j) (ret true) (ret false)

def check (l : Log m K) (v : Line m → K) (e : Line m) (k n : ℕ) :=
  decide (v (jump l.page e k) =
    gain l (jump l.page e k) n * v (jump l.page (jump l.page e k) n))

theorem check_iff : check l v e k n = true ↔ Checks l v (jump l.page e k) n :=
  decide_eq_true_iff

theorem span_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (hv : ∀ i, Cost g (val i) x₀ (v i) w h) (he : e ∉ l.flat.live) (hn : k+n ≤ 2*m) :
    Run.Meets ((span val k n (jump l.page e k) (jump l.page e (k+n))).run
      (height g) (bench x₀ l e)) (check l v e k n) (2*w+26*n+4) (testH m h) := by
  have hv' (i : Line m) : Cost g (.seq .fst (val i)) (bench x₀ l e) (v i) w h := by
    have hf : Run.Meets ((Code.fst : Code (Bench W m) W).run (height g) (bench x₀ l e))
        x₀ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    exact ⟨(Code.seq_meets hf (hv i).run).weaken (by omega) (by omega),(hv i).low⟩
  have ht := ((hv' (jump l.page e k)).sub
    ((product_ok hl hr he hn).mul (hv' (jump l.page e (k+n))))).test.run
  simp only [sub_eq_zero] at ht
  unfold check
  rw [←jump_add]
  exact ht.weaken (by omega) (by
    have := Nat.mul_le_mul_right (h+8) (show n ≤ 2*m by omega)
    unfold testH;omega)

theorem equal_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (hv : ∀ i, Cost g (val i) x₀ (v i) w h) (he : e ∉ l.flat.live) (hn : k+n ≤ 2*m) :
    Holds (equal val e k n) (height g) (bench x₀ l e) (bench x₀ l e)
      (check l v e k n) (testW m w+26*n) (testH m h) := by
  have hi := label_ok e (vertex_ok hl x₀ e (k:=k) (by omega))
  have hj := label_ok e (vertex_ok hl x₀ e hn)
  have hm := span_ok hl hr hv he hn
  have ht : Holds (test (span val k n (jump l.page e k) (jump l.page e (k+n)))
      (ret true) (ret false)) (height g) (bench x₀ l e) (bench x₀ l e)
      (check l v e k n) (2*w+26*n+4+1+0) (max (testH m h) 0) := by
    apply test_spec hm
    cases check l v e k n <;> exact ret_spec ..
  exact (hi.bind (hj.bind ht)).weaken (by unfold testW;omega) (by omega)

end Paid
end Rank2.Local.Chase
