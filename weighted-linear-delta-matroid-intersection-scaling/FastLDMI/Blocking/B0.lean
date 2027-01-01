import FastLDMI.Blocking.RootFinal
import FastLDMI.Blocking.LogCost

/-!
# B0, deterministic blocking at a shortest frozen HI table

The computation uses only the table, its distance, the cap and the
input index enumerations. It never reads a witness of validity.
The time depends on the number of gains actually returned.
-/

namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}


open MM Emit

variable {w : ℕ} {axis : Axis (V T I R)} {L : List (Marked (V T I R))}
    {z : Stamp (V T I R)}

variable {B : Stock T I R K} {u : Family T I R K} {rr : Axis R} {j₀ : R}

variable [Field K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}

variable [DecidableEq K] {e : V T I R ≃ Fin w}
    {state : Roster T I R K} {Z : List (Stamp (V T I R))}
variable {tt : Axis T} {m : ℕ} {s₀ : LocalTable T I R K m}
variable {ii : Axis I} {q' : Layout T I R K (Deck.Addr m)}
    {gain goal : ℕ} {ε C₀ : ℝ} {g : Seed}

def block (axis : Axis (V T I R)) (tt : Axis T) (ii : Axis I) (rr : Axis R)
    (j₀ : R) (g : Seed) (goal d : ℕ) (F : Frozen T I R K) :=
  let y := preprocess axis tt rr j₀ F d
  let z := resolve tt ii g goal d y.value.2
  (⟨z.value,6+y.cost+2+6+z.cost⟩ : Result (Solution T I))

def constant (C ε : ℝ) := 60000000*sparseFactor ε+Root.overhead C ε+420

theorem constant_pos (h : Root.Rate g ε C₀) : 0 < constant C₀ ε := by
  have := h.pos
  have := sparseFactor_pos (ε:=ε)
  unfold constant Root.overhead Root.groupRate
  positivity

def dimension (w : ℕ) := 10*(w+1)

omit [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I] [DecidableEq R] in
theorem pairs_le (ii : Axis I) (e : V T I R ≃ Fin w) : ii.len ≤ w := by
  rw [ii.length_eq,← e_size e]
  exact Fintype.card_le_of_injective (HI.snd (T:=T) (R:=R)) (by intro i j; simp [HI.snd])

omit [DecidableEq K] in
theorem Top.width (h : Top M F d j₀ s₀) (e : V T I R ≃ Fin w) : m ≤ 4*w := by
  obtain ⟨_,_,_,_,_,_,_,v⟩ := h
  exact v.height.trans (by rw [card_univ,e_size e])

private theorem output_le {w m t i : ℕ} (x : m ≤ 4*w) (y : t ≤ w) (z : i ≤ w) :
    outputCost m t i ≤ 120*(w+1)^2*tariff w := by
  have v : Sparse.Step.fee (m+m+1) ≤ tariff w :=
    (Nat.le_add_left _ _).trans (fee_le x)
  unfold outputCost
  have q : 1+(m+m+1)+t+i ≤ 10*(w+1)^2 := by nlinarith
  have k := Nat.mul_le_mul (Nat.mul_le_mul_left 10 q) v
  have h := tariff_ge w
  nlinarith [Nat.mul_le_mul_right (tariff w) (show 1 ≤ (w+1)^2 by nlinarith)]

private theorem preprocessing_le {w d a : ℕ} (x : d^2 ≤ w)
    (h : a ≤ 3200000*work w d) :
    a ≤ 16000000*(w+1)^2*tariff w := by
  have u : (d+1)^2 ≤ 4*(w+1) := by nlinarith [sq_nonneg ((d:ℤ)-1)]
  have y := Nat.mul_le_mul_right w u
  unfold work at h
  rw [← mul_assoc] at h
  exact h.trans (Nat.mul_le_mul_right _ (by nlinarith))

private theorem total_le {w d a b m t i k : ℕ} (e : Root.Rate g ε C₀) (he : 0 < ε)
    (x : d^2 ≤ w) (p : m ≤ 4*w) (q : t ≤ w) (l : i ≤ w)
    (u : a ≤ 3200000*work w d)
    (v : (b:ℝ) ≤ (outputCost m t i:ℝ)+
      (Root.overhead C₀ ε+420)*Root.scale (m+m+1+(d+1)) k ε) :
    ((6+a+2+6+b:ℕ):ℝ) ≤ constant C₀ ε*Root.scale (dimension w) k ε := by
  have credit : 6+a+2+6+outputCost m t i ≤ 20000000*((w+1)^2*tariff w) := by
    have c := preprocessing_le x u
    have r := output_le p q l
    have z := Nat.mul_le_mul_left ((w+1)^2) (tariff_ge w)
    have : 1 ≤ (w+1)^2 := by nlinarith
    rw [mul_assoc] at c r
    omega
  have spent : ((6+a+2+6+outputCost m t i:ℕ):ℝ) ≤
      20000000*(3*sparseFactor ε*Root.scale (dimension w) k ε) := by
    have r := tariff_scale he (show 8*w+1 ≤ dimension w by unfold dimension; omega) k
    refine (show _ ≤ (20000000:ℝ)*(((w+1)^2*tariff w:ℕ):ℝ) from by exact_mod_cast credit).trans ?_
    exact mul_le_mul_of_nonneg_left r (by norm_num)
  have dl : d ≤ w := by nlinarith
  have l' : m+m+1+(d+1) ≤ dimension w := by unfold dimension; omega
  have hc := e.pos
  have vl := v.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (Root.scale_mono l' he)
      (by unfold Root.overhead Root.groupRate; positivity)) _)
  push_cast at spent ⊢
  unfold constant
  linarith

set_option maxRecDepth 5000 in
theorem blocking_spec (axis : Axis (V T I R)) (tt : Axis T) (ii : Axis I)
    (rr : Axis R) (j₀ : R) (h : Root.Rate g ε C₀) (he : 0 < ε) (goal : ℕ)
    (v : F.Valid M d) (r : F.Grades d) (x : d^2 ≤ axis.len) :
    let y := block axis tt ii rr j₀ g goal d F
    Win M d goal y.value.2.2 y.value.1 y.value.2.1 ∧
    (y.cost:ℝ) ≤ constant C₀ ε * Root.scale (dimension axis.len) y.value.2.2 ε := by
  obtain ⟨u,k⟩ := preprocess_spec axis tt rr j₀ v r
  obtain ⟨z,p⟩ := resolve_spec tt ii h he goal u
  let e := (axisCode axis).value
  exact ⟨z,total_le h he x (u.width e) (terms_le tt e) (pairs_le ii e) k p⟩

end
end FastLDMI.Blocking.Regions
