import NR53.RescanNext
import NR53.AdaptField

/-! Ambient dimensions shared by every visit. The packing, rectangular array and archive bounds are monotone under the actual exchange. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan
open Finset Phase Packing Substitute.Pool Ordinary
open NR53.Interval
open Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {k : ℕ} {δ : ℝ} {d : Reader F} {r p h u t : ℕ}
variable {a : Settings} {s y : State F}
  {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 h}
open Phys.Reader
variable {N n : ℕ}

structure Room (a : Settings) (s : State F) (N : ℕ) : Prop where
  row : 14*height s+5 ≤ a.2.1.1^12
  scale : a.2.1.1^12 ≤ N
  span : 13*(width s+1) ≤ N
  page : 2*(width s+7*height s+3) ≤ N
  main : a.1.2+a.1.1+width s+1 ≤ N

theorem Room.next (r : Room a s N) (q : Open a A w L s) (v : Decoder k δ d) :
    Room a (update d a s) N := by
  obtain ⟨_,b,c⟩ := q.next v
  obtain ⟨g,z,u,t,j⟩ := r
  constructor <;> omega

theorem Room.base (r : Room a s N) (e : 0 < δ) :
    Rounds.baseExpense (query a s) ≤ 3*Rounds.pageRate δ (a.2.1.1^12) N := by
  obtain ⟨g,z,u,t,j⟩ := r
  have x : 1 ≤ a.2.1.1^12 := by omega
  have y := Rounds.page_input e x N
  have v := (le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N)
    (Nat.one_le_cast.mpr x)).trans y
  have l : ((width s:ℝ)+1)*((height s:ℝ)+1) ≤ Rounds.pageRate δ (a.2.1.1^12) N := by
    rw [mul_comm]
    exact (mul_le_mul (by exact_mod_cast (by omega : height s+1 ≤ a.2.1.1^12))
      (by exact_mod_cast (by omega : width s+1 ≤ N)) (by positivity) (by positivity)).trans y
  have b : (width s:ℝ)+a.1.1+1 ≤ N := by exact_mod_cast (by omega : width s+a.1.1+1 ≤ N)
  have m : (a.1.1:ℝ)+a.1.2+1 ≤ N := by exact_mod_cast (by omega : a.1.1+a.1.2+1 ≤ N)
  change ((width s:ℝ)+1)*((height s:ℝ)+1) + ((width s:ℝ)+a.1.1+1) +
    ((a.1.1:ℝ)+a.1.2+1) ≤ _
  linarith only [l,v,b,m]

theorem page_eq (e : 0 < u) :
    Rounds.pageRate δ (u^12) N = (u^15:ℕ)*Interval.rate δ u N := by
  unfold Rounds.pageRate Interval.rate Route.multiplier
  rw [← price_eq (g:=5/4) u (i:=15) (by norm_num),Real.rpow_add (by positivity)]
  ring

end NR53.Branched.Rescan
