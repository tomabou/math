import NR53.RatioRestart
import NR53.SparsePressFlight
import NR53.ReaderRunReask
import NR53.DelayBefore
import NR53.WindowStopBoth
import NR53.SweepBlocks
import NR53.SparsePressInvoice
import NR53.FleetSide
import NR53.OrientNew
import NR53.TerminalCompact
import NR53.HeightRate
import NR53.SweepCommon
import NR53.SweepRect

/-! Numerical archive bounds. The record count is allowed to grow logarithmically beyond the width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Phys.Reader Postorder.Split
variable {δ : ℝ} {r n m p N j u H : ℕ}

section

structure ArchiveSpace (r N n j u H : ℕ) : Prop where
  high : 14*j+5 ≤ r
  wide : 2*(n+7*j+3) ≤ N
  tall : r ≤ N
  many : 165 ≤ N
  count : u ≤ 165*N*logFactor N
  depth : logFactor H ≤ 8*logFactor N

namespace ArchiveSpace
variable (a : ArchiveSpace r N n j u H)
include a

theorem logs : logFactor u ≤ 16*logFactor N := by
  have h := a.many
  have f := a.count.trans (Nat.mul_le_mul_left (165*N) (Front.Pulse.log_linear N))
  have c : logFactor u ≤ 4*logFactor (165*N) := Launch.log_square
    (by nlinarith)
  have g : logFactor (165*N) ≤ 4*logFactor N := Launch.log_square
    (by nlinarith)
  omega

theorem books_log : logFactor (6*j+2) ≤ logFactor N := by
  have h := a.high
  have t := a.tall
  exact logFactor_mono (by omega)

theorem count_le : (u:ℝ)+1 ≤ 166*N*(logFactor N:ℝ) := by
  have l := logFactor_pos N
  have b : 1 ≤ N*logFactor N := Nat.mul_pos (by have := a.many;omega) l
  have c := a.count
  rw [Nat.mul_assoc] at c
  exact_mod_cast (by rw [Nat.mul_assoc]; omega : u+1 ≤ 166*N*logFactor N)

theorem widen : (n:ℝ)+1 ≤ N := by
  have := a.wide
  exact_mod_cast (by omega : n+1 ≤ N)

theorem rows : (j:ℝ)+1 ≤ r ∧ (↑(6*j+2):ℝ)+1 ≤ r := by
  have := a.high
  exact_mod_cast (by omega : j+1 ≤ r ∧ 6*j+2+1 ≤ r)

theorem base (e : 0 < δ) :
    (r:ℝ)*N*(logFactor N:ℝ)^2 ≤ trimmedPage δ r N := by
  exact mul_le_mul_of_nonneg_right (WideChoice.cover (by have := a.high;omega)
    (by linarith)) (by positivity)

end ArchiveSpace

end

/-! Absorb the linear terms and the logarithmic weights of the compressed records into a common rectangular cost. -/
namespace ArchiveSpace
variable (a : ArchiveSpace r N n j u H)

section

include a

theorem span : (N:ℝ) ≤ N*(logFactor N:ℝ) :=
  le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _))

theorem ht : (r:ℝ) ≤ r*(logFactor N:ℝ) :=
  le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _))

theorem lb : 1 ≤ (r:ℝ) := Nat.one_le_cast.mpr (by have := a.high; omega)

theorem line_le :
    (N:ℝ)*(logFactor N:ℝ) ≤ r*(N*(logFactor N:ℝ)) :=
  le_mul_of_one_le_left (by positivity) a.lb

theorem atom (e : 0 < δ) :
    (r:ℝ)*(N*(logFactor N:ℝ)) ≤ trimmedPage δ r N := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (le_self_pow₀ (Nat.one_le_cast.mpr (logFactor_pos _) : 1 ≤ (logFactor N:ℝ)) (by decide : 2 ≠ 0))
    (by positivity)).trans (a.base e)

theorem rectangle (e : 0 < δ) :
    (r:ℝ)*N ≤ trimmedPage δ r N := (mul_le_mul_of_nonneg_left a.span (by positivity)).trans (a.atom e)

theorem short (e : 0 < δ) : (N:ℝ) ≤ trimmedPage δ r N :=
  a.span.trans (a.line_le.trans (a.atom e))

theorem opening (e : 0 < δ) :
    Restart.openingLimit n j u H ≤ 37000*trimmedPage δ r N := by
  have w := a.wide
  have l := a.high
  have g : (n:ℝ)+4 ≤ N := by exact_mod_cast (by omega : n+4 ≤ N)
  have b : (n:ℝ)*(2*j+2) ≤ r*(N*(logFactor N:ℝ)) := by
    rw [mul_comm]
    exact mul_le_mul (by exact_mod_cast (by omega : 2*j+2 ≤ r))
      ((le_trans (by simp) a.widen).trans a.span) (by positivity) (by positivity)
  have p : (n:ℝ)+12*(n*(2*j+2)+2*u)+4 ≤ 4000*(r*(N*(logFactor N:ℝ))) := by
    linarith only [g,b,a.span,a.line_le,a.count_le,Nat.cast_nonneg (α:=ℝ) u]
  have f : (logFactor n:ℝ)+logFactor H ≤ 9*logFactor N := by
    exact_mod_cast (by have := a.depth; have := logFactor_mono (show n ≤ N by omega); omega :
      logFactor n+logFactor H ≤ 9*logFactor N)
  have k := mul_le_mul p f (by positivity) (by positivity)
  have c := mul_le_mul a.rows.1 a.widen (by positivity) (by positivity)
  unfold Restart.openingLimit Restart.readLimit Reduce.line
  push_cast
  linarith only [k,c,a.count_le,a.base e,a.line_le,a.atom e,a.rectangle e,
    Nat.cast_nonneg (α:=ℝ) u]

end

/-! Bound all auxiliary search tables without a product of the record count by the ambient width. -/
section

include a

theorem translated (e : 0 < δ) :
    Restart.translation n u (6*j+2) ≤ 183*trimmedPage δ r N := by
  have f : (logFactor u:ℝ) ≤ 16*logFactor N := by exact_mod_cast a.logs
  have p := mul_le_mul a.widen f (by positivity) (by positivity)
  have b := mul_le_mul a.rows.2 p (by positivity) (by positivity)
  have z : (n:ℝ)+u+1 ≤ 167*(N*(logFactor N:ℝ)) := by
    linarith only [a.widen,a.span,a.count_le]
  have c := mul_le_mul a.rows.2 z (by positivity) (by positivity)
  unfold Restart.translation
  linarith only [a.atom e,b,c]

theorem book_bound (e : 0 < δ) :
    Restart.books n j u (6*j+2) ≤ 499*trimmedPage δ r N := by
  have l : (logFactor (6*j+2):ℝ) ≤ logFactor N := Nat.cast_le.mpr a.books_log
  have w : (logFactor N:ℝ) ≤ r*(logFactor N:ℝ) := le_mul_of_one_le_left (by positivity) a.lb
  have q : (logFactor (6*j+2):ℝ)+j ≤ 2*(r*(logFactor N:ℝ)) := by
    linarith only [a.rows.1,a.ht,w,l]
  have k := mul_le_mul a.count_le q (by positivity) (by positivity)
  have b := mul_le_mul a.rows.2 a.widen (by positivity) (by positivity)
  have y := mul_le_mul a.rows.1 l (by positivity) (by positivity)
  have z := mul_le_mul a.count_le y (by positivity) (by positivity)
  unfold Restart.books
  linarith only [b,k,z,a.base e,a.rectangle e]

open Pages.Compressed

theorem pages (e : 0 < δ) :
    sparsePrice δ n u j (2*j) H ≤ 3824*trimmedPage δ r N := by
  have l := a.high
  have w := a.wide
  have q : Postorder.Split.charge δ n (4*j+2) (2*j) ≤ 2*trimmedPage δ r N := by
    have v := trimmed_matrix (r:=r) (N:=N) e (by omega : 2*j+2*((4*j+2)+2*j)+1 ≤ r)
      (by omega : n+2*((4*j+2)+2*j)+1 ≤ N) (by omega : n ≤ N)
    exact v
  have f : (logFactor u:ℝ)+logFactor H+1 ≤ 25*logFactor N := by
    exact_mod_cast (by have := a.logs;have := a.depth;have := logFactor_pos N;omega :
      logFactor u+logFactor H+1 ≤ 25*logFactor N)
  have b := mul_le_mul a.widen f (by positivity) (by positivity)
  have c : (u:ℝ)+(n+1)*((logFactor u:ℝ)+logFactor H+1) ≤ 191*(N*(logFactor N:ℝ)) := by
    linarith only [b,a.count_le]
  have k : 20*((j:ℝ)+↑(2*j)+1) ≤ 20*r := by
    exact_mod_cast (by omega : 20*(j+2*j+1) ≤ 20*r)
  have g := mul_le_mul k c (by positivity) (by positivity)
  unfold sparsePrice
  linarith only [q,g,a.atom e]

end

/-! A bound linear in the ambient width for one full restart, including the cost of its strict backing. -/
section

include a

theorem hand (e : 0 < δ) (c : p+m ≤ N) :
    Restart.handLimit δ p m n j u H ≤ 41020*trimmedPage δ r N := by
  have l := a.high
  have w := a.wide
  have g := trimmed_matrix e (by omega : j+(6*j+2)+1 ≤ r)
    (by omega : n+(j+(6*j+2)+1) ≤ N) (by omega : 2*(n+(j+(6*j+2)+1)) ≤ N)
  have v : Flip.budget (9/4+δ) j n ≤ 2*trimmedPage δ r N :=
    (le_mul_of_one_le_right (WideChoice.nonneg (9/4+δ) (2*j+1) (n+1))
      (by simp : 1 ≤ (logFactor n:ℝ)+1)).trans
      (trimmed_matrix e (by omega) (by omega) (by omega))
  have d : (p:ℝ)+m ≤ N := by exact_mod_cast c
  have q := a.pages e
  have h := a.opening e
  have y := a.translated e
  unfold Restart.handLimit Restart.sparseLimit Restart.fee
  dsimp only
  rw [Nat.cast_add_one,mul_comm ((logFactor _:ℝ)+1)]
  linarith only [q,h,y,g,v,d,a.short e,a.widen,Nat.cast_nonneg (α:=ℝ) N]

end

end ArchiveSpace

end NR53.Branched.Rounds
