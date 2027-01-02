import NR15.Tier.LrFinal
import NR15.Tier.ArSpeed
import NR15.Tier.ArFinal
import NR15.Run.Compile
import NR53.RatioNatural

/-! A short marked chain has simultaneous inner dimension at most M, which
may be much smaller than the square root H of the ambient rank.  Choose
the blocking stride anew after trimming each rectangle.  Then the excess
charge, even for an extremely wide white block, is N*M per mark. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Scale
open NR53 Finset Shear
open Spur (adjust ticket)
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {S : ι → ℝ}
  {a b n u k d N H M Q r p w : ℕ} {δ : ℝ} {x : Chart F}

def width (a b k : ℕ) := max k ((min a b - 1).sqrt+1)

theorem width_pos (a b k : ℕ) : 0 < width a b k :=
  Nat.lt_of_lt_of_le (Nat.succ_pos _) (le_max_right ..)

theorem width_ge (a b k : ℕ) : min b a ≤ width a b k * width a b k := by
  rw [min_comm]
  have y := Nat.lt_succ_sqrt (min a b - 1)
  simp only [Nat.succ_eq_add_one] at y
  exact (show min a b ≤ _ from by omega).trans
    (Nat.mul_le_mul (show (min a b - 1).sqrt+1 ≤ width a b k from le_max_right ..)
      (le_max_right ..))

theorem width_le (h : 0 < H) (r : k ≤ H) (v : min b a ≤ H*H) :
    width a b k ≤ H := by
  apply max_le r
  apply Nat.succ_le_of_lt
  rw [Nat.sqrt_lt]
  rw [min_comm] at v
  have := Nat.mul_pos h h
  omega

def trimChart (x : Chart F) : Chart F :=
  ((x.1.1,len x,width (size x) (cols x) (len x)),x.2)

theorem reduced (v : Fits x n 4 p) :
    Fits (trimChart x) (max (size x) (cols x)) 4 p := by
  obtain ⟨q,f⟩ := v.witness
  exact ⟨⟨v.inside,v.diag⟩,⟨q,⟨f.fixed,f.cover⟩⟩,v.depth,
    width_pos ..,le_max_left ..,width_ge ..,le_max_right ..,le_max_left ..⟩

theorem resized (v : Fits x n 4 p) : applied (trimChart x) = applied x := by
  funext i j
  by_cases a : i < size x
  · by_cases b : j < cols x
    · rw [apply_spec v a b,apply_spec (reduced v) a b]
      rfl
    change rectangle (size x) (cols x) _ i j = rectangle (size x) (cols x) _ i j
    rw [rectangle,rectangle,tab_in _ _ a,tab_in _ _ a,tab_out _ _ (le_of_not_gt b),
      tab_out _ _ (le_of_not_gt b)]
  change rectangle (size x) (cols x) _ i j = rectangle (size x) (cols x) _ i j
  rw [rectangle,rectangle,tab_out _ _ (le_of_not_gt a),tab_out _ _ (le_of_not_gt a)]

def bottom (x : Chart F) := min (size x) (cols x) - 1

theorem paid_trim (z : ι → Chart F) (q : Budget S)
    (r : ∀ i, (size (z i):ℝ) ≤ S i) :
    Paid F z (fun i => trimChart (z i)) S := by
  have a : Fixed F (fun x : Chart F => bottom x) := by
    simp only [bottom,min_def]
    circuit
  have y := (a.paid z q).seq (Ordinary.Route.SquareRoot.paid_sqrt F (fun i => bottom (z i))
    q (fun i => (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (min_le_left ..))).trans (r i)))
  have c : Fixed F (fun v : Chart F × ℕ =>
      (((v.1.1.1,len v.1,max (len v.1) (v.2+1)),v.1.2) : Chart F)) := by
    simp only [max_def]
    circuit
  exact (Paid.input.pair y).thenFixed c q

structure Short (N H M u b k : ℕ) : Prop where
  positive : 0 < M
  lower : M ≤ H
  length : k ≤ M

theorem Short.cost (f : Short N H M u b k)
    (i : 0 < N) (s : u ≤ N) (r : b ≤ N) (y : k ≤ N)
    (w : min b u ≤ H*H) (δ₀ : 0 ≤ δ) (p : ℕ) (hp : p ≤ k) :
    Shear.shortPrice δ u b k (width u b k) (max u b) 4 p ≤
      adjust δ H (ticket N M b k u p) := by
  have c := width_le (f.positive.trans_le f.lower) (f.length.trans f.lower) w

  have z : max u b * width u b k * p ≤ N*M*p + 4*(u*b) := by
    rcases le_or_gt (min b u) (M*M) with e|e
    · exact (Nat.mul_le_mul_right p
        (Nat.mul_le_mul (max_le s r) (width_le f.positive f.length e))).trans (Nat.le_add_right ..)
    rw [min_comm] at e
    have t : width u b k ≤ (min u b - 1).sqrt+1 := by
      apply max_le _ le_rfl
      apply f.length.trans
      have : M ≤ (min u b - 1).sqrt := Nat.le_sqrt.mpr (by omega)
      omega
    have g := Nat.mul_le_mul t (hp.trans f.length)
    have l := Nat.le_mul_of_pos_left M f.positive
    have j := Nat.mul_le_mul (show M ≤ (min u b - 1).sqrt from Nat.le_sqrt.mpr (by omega))
      (show M ≤ (min u b - 1).sqrt from Nat.le_sqrt.mpr (by omega))
    have t₁ := Nat.mul_le_mul_left (min u b - 1).sqrt
      (show M ≤ (min u b - 1).sqrt from Nat.le_sqrt.mpr (by omega))
    have t₂ := Nat.sqrt_le (min u b - 1)
    have t₃ : width u b k * p ≤ 4*min u b := by rw [Nat.succ_mul] at g;omega
    rw [mul_assoc]
    apply le_trans _ (Nat.le_add_left _ _)
    refine (Nat.mul_le_mul_left (max u b) t₃).trans_eq ?_
    rcases le_total u b with d|d
    · rw [max_eq_right d,min_eq_left d];ring
    rw [max_eq_left d,min_eq_right d];ring
  refine mul_le_mul
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.mul_le_mul c c)) δ₀)
    (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _) (by positivity)
  have l := logFactor_mono s
  have v := Spur.logarithm N
  let g := k+logFactor u+2+b*(4+5)
  have y₀ : g ≤ 16*N := by unfold g;omega
  have m : g ≤ 9*(M+logFactor N+b+1) := by have := f.length;unfold g;omega
  have e := Nat.mul_le_mul_left (k+2) y₀
  have t := Nat.mul_le_mul_left u m
  change 2*((u+k+2)*g+max u b * width u b k*p) ≤ 64*(N*(k+1+M*p) + u*(M+logFactor N+b+1))
  nlinarith only [e,t,z,Nat.zero_le (u*(M+logFactor N+b+1)),
    Nat.zero_le (N*k),Nat.zero_le (N*M*p),Nat.zero_le (u*b),Nat.zero_le (u*(M+logFactor N+1))]

theorem paid_output (v : ι → Compact.Pair F) (a : 0 < δ) (N D : ι → ℕ)
    (y : ∀ i, Compact.Closed (v i).1 (v i).2)
    (e : ∀ i, Fits (v i).2 (N i) 4 (D i))
    (p : ∀ i, area (size (v i).2) (len (v i).2) ≤ S i)
    (r : ∀ i, shortPrice δ (Compact.count (v i).1) (cols (v i).2) (len (v i).2)
      (width (Compact.count (v i).1) (cols (v i).2) (len (v i).2))
      (max (Compact.count (v i).1) (cols (v i).2)) 4 (D i) ≤ S i) :
    Paid F v (fun i => Compact.output (v i).1 (v i).2) S := by
  have b₀ : Budget S := fun i => (area_one _ _).trans (p i)
  have u (i) := (area_ok _ _).1.trans (p i)
  have l (i) := (Nat.cast_le.mpr (y i).toRuns.bound).trans (u i)
  have z := Compact.pay_trim v b₀ (fun i => (area_ok _ _).2.1.trans (p i)) l
  let t := fun i => Compact.trim (v i).1 (v i).2
  have m := (z.seq (paid_trim t b₀ l)).seq ((shortClaim a (fun i => trimChart (t i))
    (fun i => max (size (t i)) (cols (t i))) (fun _ => 4) D
    (fun i => reduced ((y i).fits (e i)))).mono r)
  have g := m.congr (fun i => resized ((y i).fits (e i)))
  exact (Paid.input.pair g).seq (Compact.pay_merge _ b₀ u)

end NR15.Root.Scale
