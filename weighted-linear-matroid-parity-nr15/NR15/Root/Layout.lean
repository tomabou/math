import NR15.Root.Widths
import NR53.PopulationCost

/-! Derive the actual square, column batch, pointer and diagonal sizes
from the same integer data. No reals in the runtime selector. -/
set_option autoImplicit false
namespace NR15.Root.Short
open NR53 Real
variable {R G W : ℕ} {q p : ℝ}

def diagonal (R G : ℕ) := slice R (splitCount G)
def ordinary (R G : ℕ) := slice R (G*splitCount G^2)
def pointers (R G : ℕ) := slice R (G*splitCount G)
def rows (R G : ℕ) := slice R G

abbrev Layout := ℕ × ℕ × ℕ × ℕ × ℕ
def layout (R G : ℕ) : Layout :=
  (splitCount G,diagonal R G,ordinary R G,pointers R G,rows R G)

theorem dimensions (hr : 1 < R) (hg : 0 < G) (h : Chart (level R G) q p) :
    let g := level R G
    Sizes R (1-ell g) (diagonal R G) ∧ Sizes R (mu g) (ordinary R G) ∧
      Sizes R (1-g-ell g) (pointers R G) ∧ Sizes R (1-g) (rows R G) := by
  dsimp only
  have pr : (0:ℝ) < R := by positivity
  have pg : 0 ≤ level R G := h.gamma
  have lg : level R G ≤ 1/5 := h.high
  have a := pow_level hr hg
  have t := roof_pos (roof (G^3))
  change 0 < splitCount G at t
  obtain ⟨l,u⟩ := splits hr hg
  refine ⟨sizes hr t (by unfold ell; linarith) (by unfold ell; linarith) l
    (u.trans (by gcongr; norm_num)),?_,?_,?_⟩
  · have eq : mu (level R G) = 1 - (level R G + 2*ell (level R G)) := by
      unfold mu; ring
    rw [eq]
    refine sizes hr (Nat.mul_pos hg (pow_pos t 2)) (by unfold ell; linarith)
      (by unfold ell; linarith) ?_ ?_
    · rw [rpow_add pr,mul_comm (2:ℝ),Real.rpow_mul pr.le,Real.rpow_two,a]
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) (by positivity)
    · rw [rpow_add pr,mul_comm (2:ℝ),Real.rpow_mul pr.le,Real.rpow_two,a]
      push_cast
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 2)
        (Nat.cast_nonneg (α:=ℝ) G)).trans_eq (by ring)
  · rw [sub_sub]
    refine sizes hr (Nat.mul_pos hg t) (by unfold ell; linarith) (by unfold ell; linarith) ?_ ?_
    · rw [rpow_add pr,a,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left l (by positivity)
    · rw [rpow_add pr,a,Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg G)).trans ?_
      rw [← mul_assoc,mul_comm (G:ℝ),mul_assoc]
      gcongr; norm_num
  · exact sizes hr hg pg (by linarith) a.le (by rw [a]; linarith)

def useLight (R G W : ℕ) : Bool := decide (G^8 < R) && decide (W^6 ≤ R^3*G^8)
def useMedium (R G : ℕ) : Bool := decide (R ≤ G^8) && decide (G^5 < R)

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*}
  {input : I → X} {r g : I → ℕ} {T : I → ℝ}

theorem power (k : ℕ) : Fixed F (fun n : ℕ => n^k) := by
  induction k with
  | zero => simpa using Fixed.num (F := F) (X := ℕ) 1
  | succ k h => simpa only [pow_succ] using h.times Fixed.var

theorem fixed_tests : Fixed F (fun x : ℕ × ℕ × ℕ =>
    (useLight x.1 x.2.1 x.2.2,useMedium x.1 x.2.1)) := by
  have t := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have a := t.snd.fst.seq (power 8)
  have b := t.snd.fst.seq (power 5)
  have c := t.fst.seq (power 3)
  have d := t.snd.snd.seq (power 6)
  exact ((a.lt t.fst).both (d.leN (c.times a))).pair ((t.fst.leN a).both (b.lt t.fst))

theorem fixed_slice {s t : X → ℕ} (a : Fixed F s) (b : Fixed F t) :
    Fixed F (fun x => slice (s x) (t x)) := Fixed.by_test (a.lt b) (.num 1) (a.quot b)

theorem paid_layout (bud : Budget T) (hg : ∀ i, 0 < g i)
    (small : ∀ i, g i ^ 5 ≤ r i) (size : ∀ i, (r i:ℝ) ≤ T i)
    (pr : Paid F input r T) (pg : Paid F input g T) :
    Paid F input (fun i => layout (r i) (g i)) T := by
  have l (i) : ((g i^3:ℕ):ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((Nat.pow_le_pow_right (hg i) (by decide : 3 ≤ 5)).trans
      (small i))).trans (size i)
  have z (i) : 0 < g i^3 := Nat.pow_pos (hg i)
  have u := (pg.thenFixed (power 3) bud).seq (paid_roof F _ bud z l)
  have v := u.seq (paid_roof F _ bud (fun i => roof_pos _) (fun i =>
    (Nat.cast_le.mpr (roof_le (z i))).trans (l i)))
  have t := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have d := fixed_slice t.fst t.snd.snd
  have m := fixed_slice t.fst (t.snd.fst.times (t.snd.snd.seq (power 2)))
  have p := fixed_slice t.fst (t.snd.fst.times t.snd.snd)
  exact (pr.pair (pg.pair v)).thenFixed
    (t.snd.snd.pair (d.pair (m.pair (p.pair (fixed_slice t.fst t.snd.fst))))) bud
end
end NR15.Root.Short
