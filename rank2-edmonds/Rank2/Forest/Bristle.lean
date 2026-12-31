import Rank2.Forest.DetectPins
import Rank2.Forest.ThinSpeed
import Rank2.PolynomialCost
import Rank2.Integral

/-! Charging a fresh supplementary panel by its number of rows.
In particular, an empty panel uses no field operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Bristle
open Elim Code Run Polynomial Thin
open scoped Classical

variable {I K : Type} [Fintype I] [Field K] [DecidableEq K]
    {m k n c h w : ℕ} {ε D : ℝ} {P : ℕ[X]} {A : Wire}

def blank (J : Type) : Choice J :=
  ⟨0,⟨Fin.elim0,fun i => Fin.elim0 i⟩⟩

def capacity (D ε : ℝ) (m k : ℕ) :=
  ⌈(D+20)*((2*m:ℝ) + 2*width k)*(2*width k:ℝ)^(1/4+ε)⌉₊

theorem charged (hd : 0 < D) (he : 0 < ε) (hn : 0 < n) (ht : n ≤ 2*k)
    (hw : (w:ℝ) ≤ D*((2*m:ℝ)+n)*(n:ℝ)^(5/4+ε)) :
    matCost n (2*m) 4 + inspectW n (2*m) w ≤ n * capacity D ε m k := by
  have h₁ : (n:ℝ) ≤ 2*width k := by exact_mod_cast (show n ≤ 2*width k by unfold width; omega)
  have h₂ : (1:ℝ) ≤ 2*width k := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans h₁
  have h₃ := Real.one_le_rpow h₂ (show 0 ≤ 1/4+ε by positivity)
  have hs : (n:ℝ)^(5/4+ε) ≤ (n:ℝ)*(2*width k:ℝ)^(1/4+ε) := by
    rw [show 5/4+ε = 1+(1/4+ε) by ring,Real.rpow_add (by positivity),Real.rpow_one]
    gcongr
  have ha : (w:ℝ) ≤ D*(2*m+2*width k)*(n*(2*width k:ℝ)^(1/4+ε)) := hw.trans (by gcongr)
  have hb := mul_le_mul_of_nonneg_left h₃
    (show (0:ℝ) ≤ (n:ℝ) * 20 * (2*m+2*width k) by positivity)
  unfold matCost inspectW
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Nat.le_ceil ((D+20)*((2*m:ℝ) + 2*width k)*(2*width k:ℝ)^(1/4+ε)))
    (Nat.cast_nonneg _))
  linarith only [ha,hb,mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg n),
    show (0:ℝ) ≤ n*m by positivity, Nat.cast_nonneg (α := ℝ) n]

theorem height_poly (C : ℕ) :
    ∃ P : ℕ[X], ∀ m k n h : ℕ, n ≤ 2*k →
      inspectH (8*n) (C*(8*n)) h ≤ P.eval (m+k+h) := by
  let A := {i : ℕ × ℕ × ℕ × ℕ // i.2.2.1 ≤ 2*i.2.1}
  let L := fun i : A => i.val.1+i.val.2.1+i.val.2.2.2
  have hk : Poly L (fun i : A => i.val.2.1) := Poly.basic (fun i => by unfold L; omega)
  have hh : Poly L (fun i : A => i.val.2.2.2) := Poly.basic (fun _ => Nat.le_add_left ..)
  have hn : Poly L (fun i : A => i.val.2.2.1) :=
    ((Poly.const _ 2).mul hk).mono (fun i => i.property)
  have ht := (Poly.const _ 8).mul hn
  obtain ⟨P,hP⟩ := hh.add (ht.gauss hh ((Poly.const _ C).mul ht))
  refine ⟨P,fun m k n h he => ?_⟩
  exact (max_le (Nat.le_add_right ..) (Nat.le_add_left ..)).trans (hP ⟨(m,k,n,h),he⟩)

def Supplied (m k c : ℕ) (P : ℕ[X]) :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (A : Wire) (a : Bank A I (Line m)),
  ∃ q : Select A (Choice (Line m)), Fintype.card I ≤ 2*k →
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (x : A K) (h : ℕ)
      (M : Matrix I (Line m) K), Delivers g a x M 4 h →
      Selects g q x (fun r => r.1 ≤ Fintype.card I ∧ Space.Hits M r.2)
        (Fintype.card I*c) (P.eval (m+k+h))

theorem supply (he : 0 < ε) :
    ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ m k : ℕ, Supplied m k (capacity D ε m k) P := by
  have h := Thin.speed (s := 9/4+ε) (by linarith)
    (Elim.speed_of_square (by linarith) (MM.square he))
  rw [show 9/4+ε-1 = 5/4+ε by ring] at h
  obtain ⟨C,D,hd,h⟩ := h
  obtain ⟨P,hP⟩ := height_poly C
  refine ⟨D,P,hd,?_⟩
  intro m k I _ _ A a
  by_cases hn : 0 < Fintype.card I
  · obtain ⟨p,w,hp,hw⟩ := h (Fintype.card I) hn I (Line m) le_rfl
    refine ⟨identify p (matrix a),?_⟩
    intro hi K _ _ g x t M hm
    have ha : Expr g (matrix a) x M (matCost (Fintype.card I) (Fintype.card (Line m)) 4) t :=
      ⟨hm.pack,hm.small⟩
    refine (identified hp ha).weaken ?_ (hP m k _ _ hi)
    rw [show Fintype.card (Line m) = 2*m by simp [Line,mul_comm]] at hw ⊢
    push_cast at hw
    exact charged hd he hn hi hw
  · have hi := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)
    refine ⟨.label (blank _),?_⟩
    intro _ K _ _ g x t M _
    exact Selects.label ⟨Nat.zero_le _,0,Matrix.ext fun i => isEmptyElim i⟩

end Rank2.Forest.Bristle
