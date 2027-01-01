module

public import Delta.Window

/-! A polynomial cell is represented by its coefficients. HasP universally
quantifies the index so that reads can be used above a proven length, where
the answer is the literal zero. -/
@[expose] public section

namespace Delta
open Polynomial Matrix Finset View
noncomputable section

variable {W F I J K : Type*} [Field F] {Γ Δ : View W F}
    {A B : W → Matrix I J F[X]} {h d n : ℕ} {r : Rate}

def View.HasP (Γ : View W F) (A : W → Matrix I J F[X]) :=
  ∀ i j k, Γ.Has fun w => (A w i j).coeff k

def View.First (Γ : View W F) (A : W → Matrix I J F[X]) (h : ℕ) :=
  ∀ i j k, k < h → Γ.Has fun w => (A w i j).coeff k

abbrev BuildP (r : Rate) (Γ : View W F) (n : ℕ) (A : W → Matrix I J F[X]) :=
  Plan r Γ n fun Δ => Δ.HasP A

theorem View.HasP.mono (ha : Γ.HasP A) (e : Γ ≤ Δ) : Δ.HasP A :=
  fun i j k => (ha i j k).mono e

theorem View.First.shorter (ha : Γ.First A h) (e : d ≤ h) : Γ.First A d :=
  fun i j k hl => ha i j k (hl.trans_le e)

theorem View.HasP.first (ha : Γ.HasP A) (h) : Γ.First A h := fun i j k _ => ha i j k

theorem View.HasP.sub {I' J' : Type*} (ha : Γ.HasP A) (i : I' → I) (j : J' → J) :
    Γ.HasP fun w => (A w).submatrix i j := fun _ _ _ => ha _ _ _

theorem View.HasP.congr (ha : Γ.HasP A) (e : ∀ w, Γ.live w → A w = B w) : Γ.HasP B :=
  fun i j k => (ha i j k).congr fun w hw => by rw [e w hw]

theorem BuildP.congr (ha : BuildP r Γ n A) (e : ∀ w, Γ.live w → A w = B w) :
    BuildP r Γ n B := ha.post fun _ h m => m.congr fun w hw => e _ (h.1 w hw)

theorem View.HasP.skip (ha : Γ.HasP A) (d) : Γ.HasP fun w => (A w).map (Delta.skip d) := by
  intro i j k
  simp only [map_apply, skip_coeff]
  exact ha _ _ _

theorem View.First.take (ha : Γ.First A h) : Γ.HasP fun w => (A w).map (Delta.take h) := by
  intro i j k
  by_cases hk : k < h
  · exact (ha i j k hk).congr fun _ _ => (take_low _ hk).symm
  · exact Γ.zero.congr fun _ _ => (take_high _ (le_of_not_gt hk)).symm

theorem View.HasP.cols {B : W → Matrix I K F[X]} (ha : Γ.HasP A) (hb : Γ.HasP B) :
    Γ.HasP fun w => fromCols (A w) (B w) := by
  rintro i (j|j) k
  · exact ha i j k
  · exact hb i j k

theorem View.Mat.const {M : W → Matrix I J F} (hm : Γ.Mat M) :
    Γ.HasP fun w => (M w).map C := by
  intro i j k
  simp only [Matrix.map_apply, coeff_C]
  by_cases hk : k = 0
  · simpa [hk] using hm i j
  · simp only [hk, ↓reduceIte]; exact Γ.zero

theorem View.pzero (Γ : View W F) : Γ.HasP fun _ => (0 : Matrix I J F[X]) := by
  intro i j k
  simp only [Matrix.zero_apply, coeff_zero]; exact Γ.zero

theorem View.pone [DecidableEq I] (Γ : View W F) :
    Γ.HasP fun _ => (1 : Matrix I I F[X]) := by
  intro i j k
  by_cases hi : i = j
  · subst j
    rw [show (fun _ : W => ((1 : Matrix I I F[X]) i i).coeff k) =
      (fun _ : W => if k = 0 then (1 : F) else 0) by simp [coeff_one]]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; exact Γ.one
    · simp only [hk, ↓reduceIte]; exact Γ.zero
  · simp only [Matrix.one_apply_ne hi, coeff_zero]; exact Γ.zero

variable [Fintype I] [Fintype J]

theorem buildBounded {s : J → ℕ}
    (bound : ∀ w, Γ.live w → Bound (A w) 0 s)
    (compute : ∀ i j k, k ≤ s j → Build r Γ n fun w => (A w i j).coeff k) :
    BuildP r Γ (Fintype.card I * (mass s + Fintype.card J) * n) A := by
  let T := (j : J) × Fin (s j + 1)
  have ht : Fintype.card T = mass s + Fintype.card J := by
    simp [T, Fintype.card_sigma, sum_add_distrib, mass]
  let f := fun a : I × T => fun w => (A w a.1 a.2.1).coeff a.2.2
  have h := Plan.uniform (P := fun a Δ => Δ.Has (f a)) (n := n)
    (fun _ _ _ e hv => hv.mono e)
    (fun a => compute _ _ _ (Nat.le_of_lt_succ a.2.2.isLt))
  rw [Fintype.card_prod, ht] at h
  refine h.post ?_
  intro Δ e hh i j k
  by_cases hk : k ≤ s j
  · exact hh (i, ⟨j, ⟨k, Nat.lt_succ_of_le hk⟩⟩)
  · exact Δ.zero.congr fun w hw =>
      (coeff_eq_zero_of_natDegree_lt (((bound w (e.1 w hw) i j).erase).trans_lt
        (lt_of_not_ge hk))).symm

theorem buildSmall (bound : ∀ w, Γ.live w → Small (A w) d)
    (compute : ∀ i j k, k ≤ d → Build r Γ n fun w => (A w i j).coeff k) :
    BuildP r Γ (Fintype.card I * Fintype.card J * (d+1) * n) A := by
  have h := buildBounded (s := fun _ => d) (A := A) (r := r)
    (fun w hw i j _ => by simpa using bound w hw i j) compute
  simpa [mass, Nat.mul_add, Nat.mul_assoc] using h

theorem addP {s : J → ℕ} (ha : Γ.HasP A) (hb : Γ.HasP B)
    (ba : ∀ w, Γ.live w → Bound (A w) 0 s) (bb : ∀ w, Γ.live w → Bound (B w) 0 s) :
    BuildP r Γ (Fintype.card I * (mass s + Fintype.card J) * 1) fun w => A w + B w := by
  refine buildBounded (s := s) (fun w hw => (ba w hw).add (bb w hw)) ?_
  intro i j k _
  simp only [Matrix.add_apply, coeff_add]
  exact (ha i j k).plus (hb i j k)

/-- Specification proved by the convolution algorithm. p pays also for
one shift-ordered profile at any width up to D. -/
structure Fast (W F : Type*) [Field F] (r : Rate) (D p : ℕ) : Prop where
  price : 20*r.price*(Nat.clog 2 D + 1) ≤ p
  product : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {Γ : View W F}
      {A : W → Matrix I J F[X]} {B : W → Matrix J K F[X]} {b d : ℕ},
    0 < b → b ≤ r.limit → Fintype.card I ≤ b → Fintype.card J ≤ b → Fintype.card K ≤ b →
    0 < d → d ≤ D → Γ.HasP A → Γ.HasP B →
    (∀ w, Γ.live w → Small (A w) d) → (∀ w, Γ.live w → Small (B w) d) →
    BuildP r Γ (p*b*b*d) (fun w => A w * B w)

theorem Fast.pos {D p : ℕ} (h : Fast W F r D p) : 0 < p :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) r.pos) (Nat.succ_pos _)) h.price

end
end Delta
