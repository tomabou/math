import Rank2.StripBound

/-!
# Multiplication with a long contraction axis

Split the contracted coordinate into disjoint strips. The evaluations
have common denominators, so intermediate sums need only one additional
bit per strip. This also lets us use a single rectangular exponent at
the batching threshold, with linear growth beyond it.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Stripe
open Matrix MM Code Run

variable {I J K : Type} [Field K] [Fintype I] [Fintype J] {n k w H b c : ℕ} {d e : K}

def step (p : Product I J (Fin n)) (a : Fin k) :
    Code (Args I J (Fin k × Fin n)) (Mat I J) :=
  call p (matrix fun i t => get .fst i (a,t)) (.tab fun t => atIdx .snd (a,t))

def terms (p : Product I J (Fin n)) (k : ℕ) :
    Code (Args I J (Fin k × Fin n)) (Table (Fin k) (Mat I J)) :=
  .tab (step p)

def shared (p : Product I J (Fin n)) (k : ℕ) : Product I J (Fin k × Fin n) :=
  (terms p k).seq (matrix fun i j => sumF fun a => get (atIdx .arg a) i j)

def stepW (i n w : ℕ) := matCost i n 4 + n*4 + w
def sharedW (i j n k w : ℕ) := k * (stepW i n w + 2) + matCost i j (7*k+1)

def piece (B : Matrix I (Fin k × Fin n) K) (C : Matrix (Fin k × Fin n) J K) (a : Fin k) :=
  B.submatrix id (fun t => (a,t)) * C.submatrix (fun t => (a,t)) id

theorem piece_sum (B : Matrix I (Fin k × Fin n) K) (C : Matrix (Fin k × Fin n) J K) (i j) :
    (B*C) i j = ∑ a, piece B C a i j := by
  simp [Matrix.mul_apply,piece,Fintype.sum_prod_type]

variable [DecidableEq K] {g : Gauge K}
    {B : Matrix I (Fin k × Fin n) K} {C : Matrix (Fin k × Fin n) J K}
    {p : Product I J (Fin n)}

theorem step_meets (hp : Valid p w H) (hB : Panel g d b B) (hC : Panel g e c C) (a : Fin k) :
    Reads g (step p a) (B,C) (piece B C a) (stepW (Fintype.card I) n w) (b+c+H+2) ∧
      Panel g (d*e) (b+c+H) (piece B C a) := by
  let f : Fin n → Fin k × Fin n := fun t => (a,t)
  have h₁ : Reads g (.fst : Code (Args I J (Fin k × Fin n)) _) (B,C) B 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Reads g (.snd : Code (Args I J (Fin k × Fin n)) _) (B,C) C 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₃ : Panel g d b (B.submatrix id f) := ⟨hB.pos,hB.bound,fun _ _ => hB.entry _ _⟩
  have h₄ : Panel g e c (C.submatrix f id) := ⟨hC.pos,hC.bound,fun _ _ => hC.entry _ _⟩
  have h₅ := matrix_meets (M := B.submatrix id f) (f := fun i t => get .fst i (f t))
    (fun i t => get_meets i (f t) h₁)
  have h₆ := Code.tab_meets (fun t => atIdx_meets (f t) h₂)
  rw [Fintype.card_fin] at h₅ h₆
  obtain ⟨hr,ht⟩ := hp K g h₃ h₄
  exact ⟨(call_meets h₅ h₆ hr).weaken le_rfl (by omega),ht⟩

theorem shared_ok (hp : Valid p w H) (k : ℕ) :
    Valid (shared p k) (sharedW (Fintype.card I) (Fintype.card J) n k w) (H+k) := by
  intro K _ _ g d e b c B C hB hC
  have hr := Code.tab_meets (fun a => (step_meets hp hB hC a).1)
  rw [Fintype.card_fin] at hr
  have hd := mul_ne_zero hB.pos hC.pos
  have hb : ValidScale g (b+c+H) (d*e) :=
      (hB.bound.mul hC.bound).mono (Nat.le_add_right ..)
  let x : Table (Fin k) (Mat I J) K := fun a => piece B C a
  have hm (i : I) (j : J) :
      Computes g (sumF fun a => get (atIdx .arg a) i j) x ((B*C) i j)
        (7*k+1) (d*e) (b+c+H+k) := by
    rw [piece_sum]
    have hq (a : Fin k) :
        Reads g (atIdx .arg a) x (piece B C a) 2 (b+c+H+2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
    simpa only [Fintype.card_fin] using sumF_computes hd hb
      (fun a => get_computes i j (hq a) (step_meets hp hB hC a).2)
  obtain ⟨hw,hv⟩ := matrix_computes hd
    (hb.mono (Nat.le_add_right ..)) hm
  rw [← Nat.add_assoc]
  exact ⟨(seq_meets hr hw).weaken le_rfl (by omega),hv⟩

end Rank2.Forest.Stripe
