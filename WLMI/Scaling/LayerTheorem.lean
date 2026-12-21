import WLMI.Scaling.LayerDigitCost

/-! # Signed leading digits with no floor instruction -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Finset
variable {u w : Wt n} {M : ℝ} {k : ℕ} {s : Finset (Fin n)} {v : Config K r n}

/-- Scale-free interval representation. The number stored by the
program is the remainder itself, with no division by M. -/
structure Rounded (M : ℝ) (w : Wt n) (k : ℕ) (z : Prices n) : Prop where
  integral : Grid z.1
  lo : ∀ e, -M ≤ z.2 e
  hi : ∀ e, z.2 e ≤ M
  eq : ∀ e, 2^k * w e = M * z.1 e + z.2 e

def Within (M : ℝ) (w : Wt n) := ∀ e, -M ≤ w e ∧ w e ≤ M

def sign (x : ℝ) := if x ≤ 0 then (0:ℝ) - 1 else 1
def deduct (M x : ℝ) := if x ≤ 0 then x+x+M else x+x-M
def newWeights (M : ℝ) (z : Prices n) : Prices n :=
  (fun i => z.1 i + z.1 i + sign (z.2 i),fun i => deduct M (z.2 i))

theorem startWeights (h : Within M w) : Rounded M w 0 (0,w) :=
  ⟨fun _ => whole_zero,fun i => (h i).1,fun i => (h i).2,fun i => by simp⟩

variable {z : Prices n}

theorem Rounded.next (h : Rounded M w k z) : Next z.1 (newWeights M z).1 := by
  refine ⟨?_,?_,?_⟩
  · intro e
    apply Whole.add ((h.integral e).add (h.integral e))
    unfold sign
    split
    · exact whole_zero.sub whole_one
    · exact whole_one
  · intro e
    simp only [newWeights,sign]; split <;> linarith
  · intro e
    simp only [newWeights,sign]; split <;> linarith

theorem Rounded.more (h : Rounded M w k z) : Rounded M w (k+1) (newWeights M z) := by
  refine ⟨h.next.integral,?_,?_,?_⟩
  · intro e
    simp only [newWeights,deduct]; split <;> linarith [h.lo e]
  · intro e
    simp only [newWeights,deduct]; split <;> linarith [h.hi e]
  · intro e
    rw [pow_succ',mul_assoc,h.eq]
    simp only [newWeights,deduct,sign]; split <;> ring

end WLMI.Layer
end

/-! # Initialization and digit arithmetic compiled to scalar instructions -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}

abbrev BlankIn (K : Type) (r n : ℕ) :=
  Tab K r n × Tab K r n × Wt r × Wt r × Wt n

def blankCode : Build K (fun l : BlankIn K r n => blank l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2)
    (100+r*30+n*10) := by
  apply Build.limit
  · unfold blank
    apply pair
    · apply pair
      · apply pair <;> apply pair
        · scalar
        · exact vacantCode
        · scalar
        · exact vacantCode
      · apply pair
        · scalar
        · apply pair
          · exact table (natural _)
          · exact pair (table (natural _)) (table (natural _))
    · scalar
  · ring_nf; omega

def originCode : Build K (fun z : Tab K r n × Tab K r n => origin z.1 z.2)
    (120+r*40+n*15) := by
  apply Build.limit
  · apply Build.seq (q := blankCode)
      (f := fun z : Tab K r n × Tab K r n => (z.1,z.2,(0 : Wt r),(0 : Wt r),(0 : Wt n)))
    exact pair (atom .fst) (pair (atom .snd) (pair (table (atom .zero))
      (pair (table (atom .zero)) (table (atom .zero)))))
  · ring_nf; omega

def doubleCode : Build K (@double m) (1+m*25) := by
  apply Build.limit
  · apply table; unfold double; scalar
  · ring_nf; omega

def remainderCode : Build K (fun z : Wt n × Wt n => complement z.1 z.2)
    (1+n*50) := by
  apply Build.limit
  · apply table; unfold complement double; scalar
  · ring_nf; omega

def beginCode (N : Normalize.Builder K r n t) :
    Build K (fun z : InputC K r n => beginDigit N z.1 z.2) (200+r*60+n*90+t) := by
  apply Build.limit
  · apply Build.seq (q := blankCode)
      (f := fun z : InputC K r n => (z.2.tab.1.1,
        (N.out z.2.tab.2.1 (complement z.1 z.2.2)).1,double z.2.X,
        (N.out z.2.tab.2.1 (complement z.1 z.2.2)).2,double z.2.2))
    apply share (f := fun z : InputC K r n => N.out z.2.tab.2.1 (complement z.1 z.2.2))
      (g := fun z g => (z.2.tab.1.1,g.1,double z.2.X,g.2,double z.2.2))
    · apply Build.seq (q := N.code)
        (f := fun z : InputC K r n => (z.2.tab.2.1, complement z.1 z.2.2))
      apply pair
      · unfold Config.tab; scalar
      · exact (pair (atom .fst) (proj₂ (atom .snd))).seq remainderCode
    · apply pair
      · unfold Config.tab; scalar
      · apply pair
        · scalar
        · apply pair
          · apply Build.seq (q := doubleCode)
              (f := fun z : InputC K r n × Tab K r n × Wt r => z.1.2.X)
            unfold Config.X; scalar
          · exact pair (proj₂ (atom .snd)) ((proj₂ (proj₂ (atom .fst))).seq doubleCode)
  · ring_nf; omega

def weightsCode : Build K (fun z : ℝ × Prices n => newWeights z.1 z.2) (3+n*160) := by
  apply Build.limit
  · unfold newWeights sign deduct
    apply pair <;> apply table
    · apply radd
      · scalar
      · apply Build.cond
        · scalar
        · exact rsub (atom .zero) (atom .one)
        · exact atom .one
    · scalar
  · norm_num; ring_nf; omega

end WLMI.Layer
end

/-! # Exact cost run of a sequence of signed leading digits -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Model Model.Build
variable [DecidableEq K] {X : Type} {m d k t : ℕ}

abbrev Stage (K : Type) (r n : ℕ) := ℝ × Prices n × Config K r n
abbrev Signed (K : Type) (r n : ℕ) := ℝ × Input K r n

structure StageOK (D F : Tab K r n) (w : Wt n) (M : ℝ) (k : ℕ)
    (a : Stage K r n) : Prop where
  unit : a.1 = M
  coeff : Rounded M w k a.2.1
  ordered : Ordered D F a.2.1.1 a.2.2
  full : defect a.2.2.tab = 0

def seedCode : Build K (fun z : Signed K r n =>
    (z.1,((0:Wt n),z.2.2.2),origin z.2.1 z.2.2.1)) (160+r*40+n*20) := by
  apply Build.limit
  · apply pair
    · scalar
    · apply pair
      · exact pair (table (atom .zero)) (proj₂ (proj₂ (atom .snd)))
      · exact (pair (proj₁ (atom .snd)) (proj₁ (proj₂ (atom .snd)))).seq originCode
  · ring_nf; omega

variable (N : Normalize.Builder K r n m)
  {w : Wt n} {M : ℝ} {s : Finset (Fin n)}

def raisedCode : Build K (fun z : Stage K r n =>
    (z.1,newWeights z.1 z.2.1,beginDigit N (newWeights z.1 z.2.1).1 z.2.2))
    (250+r*60+n*250+m) := by
  apply Build.limit
  · apply share (f := fun z : Stage K r n => newWeights z.1 z.2.1)
      (g := fun z h => (z.1,h,beginDigit N h.1 z.2.2))
    · exact (pair (atom .fst) (proj₁ (atom .snd))).seq weightsCode
    · exact pair (proj₁ (atom .fst)) (pair (atom .snd)
        ((pair (proj₁ (atom .snd)) (proj₂ (proj₂ (atom .fst)))).seq (beginCode N)))
  · ring_nf; omega

end WLMI.Layer
end

/-! # Simplifying the cost of the explicit-table version -/
noncomputable section
namespace WLMI.Layer
open MM Gauss
variable {r n : ℕ}

theorem stretch_square (F : Square) (hr : 0 < r) :
    stretch (a := 2) (d := 1) F (2*(r+r)) ≤ 2*sqFactor F*MM.root r := by
  apply sq_le_of_le_sq
  have hs := stretch_bound (a := 2) (d := 1) F (by decide) (show 0 < 2*(r+r) by omega)
  calc
    _ ≤ (sqFactor F)^2 * (2*(r+r)) := by rw [pow_one] at hs; exact hs
    _ ≤ (sqFactor F)^2 * (2*(MM.root r ^ 2+MM.root r ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add (root_sq r) (root_sq r)))
    _ = _ := by ring

theorem root_five (hr : 0 < r) : 2*MM.root (5*r)+1 ≤ 11*MM.root r := by
  have ht : MM.root (5*r) ≤ 5 * MM.root r := by
    apply sq_le_of_le_sq
    rw [mul_pow]
    exact (root_bound (by omega : 0 < 5*r)).trans (by have := root_sq r; omega)
  have h : 0 < MM.root r := Nat.succ_pos _
  omega

end WLMI.Layer
end

/-! # Normalization by the fixed square-multiplication formula -/
noncomputable section
namespace WLMI.Layer
open MM Gauss Model
variable {K : Type} [Field K] [DecidableEq K] {r n : ℕ}

def method (P : Square) (hr : 0 < r) (hn : r ≤ n) :
    Normalize.Builder K r n
      (Normalize.time (stretch (a := 2) (d := 1) P (2*(r+r))) n r) :=
  Normalize.build (scheme P (a := 2) (d := 1) (by decide) _)
    (Fast.stretch_pos P (a := 2) (d := 1) _) hr hn

end WLMI.Layer
end
