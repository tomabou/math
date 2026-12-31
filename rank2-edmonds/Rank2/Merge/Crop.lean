import Rank2.Merge.Kit

/-! Splitting a variable interval and compiling the corresponding
table restrictions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
open Elim
variable [DecidableEq K] {M N G B W : ℕ}

def crop (c u r : ℕ) (f : Fin k → Fin s) : Code (Chart s c u r) (Chart k c u r) :=
  .pair (.pair (.tab fun i => .atIdx (.seq .fst .fst) (f i))
      (.matrix fun i j => .get (.seq .fst .snd) (liftIndex f i) (liftIndex f j)))
    (.pair (.seq .snd .fst)
      (.pair (.matrix fun i j => .get (.seq (.seq .snd .snd) .fst) i (liftIndex f j))
        (.matrix fun i j => .get (.seq (.seq .snd .snd) .snd) (liftIndex f i) j)))

theorem crop_ok (ha : Low g h (Chart s c u r) a)
    (hn : 0 < N) (hnm : N ≤ M) (hk : k ≤ N)
    (ht : Fintype.card (Block k c) ≤ N) (hj : Fintype.card (Slot u r) ≤ M)
    (f : Fin k → Fin s) :
    Cost g (crop c u r f) a (slice f a) (43*(M*N)) h := by
  have hl := Cost.fst (B:=Base s c) (D:=Both (Table (Slot u r) Scalar)
    (Both (Mat (Slot u r) (Block s c)) (Mat (Block s c) (Slot u r)))) ha.1 a.2
  have hr := Cost.snd (A:=Base s c) (B:=Both (Table (Slot u r) Scalar)
    (Both (Mat (Slot u r) (Block s c)) (Mat (Block s c) (Slot u r)))) a.1 ha.2
  have hv := Cost.table (fun i => hl.left.get (f i))
  have hc := Cost.matrix (M:=(Matrix.of a.1.2).submatrix (liftIndex f) (liftIndex f))
    (fun i j => (hl.right.get (liftIndex f i)).get (liftIndex f j))
  have hp := Cost.matrix (M:=(Matrix.of a.2.2.1).submatrix id (liftIndex f))
    (fun i j => (hr.right.left.get i).get (liftIndex f j))
  have hq := Cost.matrix (M:=(Matrix.of a.2.2.2).submatrix (liftIndex f) id)
    (fun i j => (hr.right.right.get (liftIndex f i)).get j)
  have hc₀ := area_bound hn (Or.inl ⟨ht,ht.trans hnm⟩) hnm (by decide : 4 ≤ 9)
  have hp₀ := area_bound hn (Or.inr ⟨hj,ht⟩) hnm (by decide : 4 ≤ 9)
  have hq₀ := area_bound hn (Or.inl ⟨ht,hj⟩) hnm (by decide : 4 ≤ 9)
  have hv₀ := hk.trans (hnm.trans (Nat.le_mul_of_pos_right M hn))
  rw [Fintype.card_fin] at hv
  refine ((hv.pair hc).pair (hr.left.pair (hp.pair hq))).weaken ?_ (by omega)
  norm_num at hc₀ hp₀ hq₀ ⊢
  omega

def paste {A : Wire} (l : Code A (Point n)) (q : Code A (Point m))
    (i : Fin k → Fin m) : Code A (Point (n+k)) :=
  .tab (Fin.append (fun j => atIdx l j) (fun j => atIdx q (i j)))

theorem paste_ok {A : Wire} {l : Code A (Point n)} {q : Code A (Point m)}
    {u : A K} {x : Fin n → K} {y : Fin m → K}
    (hl : Meets (l.run (height g) u) x 0 0) (hq : Meets (q.run (height g) u) y 0 0)
    (i : Fin k → Fin m) :
    Meets ((paste l q i).run (height g) u) (Fin.append x (y ∘ i)) ((n+k)*4) 0 := by
  rw [show (n+k)*4 = Fintype.card (Fin (n+k))*(2+2) by simp]
  apply Code.tab_meets
  intro j
  induction j using Fin.addCases with
  | left j => rw [Fin.append_left,Fin.append_left]; exact atIdx_meets _ hl
  | right j => rw [Fin.append_right,Fin.append_right]; exact atIdx_meets _ hq

def splice (x : Fin (n+k) → K) (y : Fin n → K) :=
  Fin.append y (x ∘ Fin.natAdd n)

omit [Field K] [DecidableEq K] in
theorem first (x : Fin (n+k) → K) (y : Fin n → K) :
    Insert (Fin.castAdd k) x y (splice x y) := by
  refine ⟨Fin.append_left _ _,fun i hi => ?_⟩
  induction i using Fin.addCases with
  | left i => exact False.elim (hi ⟨i,rfl⟩)
  | right i => rw [splice,Fin.append_right]; rfl

omit [Field K] [DecidableEq K] in
theorem second (x : Fin (n+k) → K) (y : Fin n → K) (v : Fin k → K) :
    Insert (Fin.natAdd n) (splice x y) v (Fin.append y v) := by
  refine ⟨Fin.append_right _ _,fun i hi => ?_⟩
  induction i using Fin.addCases with
  | left i => rw [splice,Fin.append_left,Fin.append_left]
  | right i => exact False.elim (hi ⟨i,rfl⟩)

end Rank2.Merge
