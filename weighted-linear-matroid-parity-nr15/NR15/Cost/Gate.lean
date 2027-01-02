import NR15.Cost.Exponent
import NR53.PaidLoop

/-!
Compute the local rank thresholds without real arithmetic. Only fixed
powers of indices are used. A comparison in the scan is charged through
the NR53 primitive language, as are the loop tests and the two band tests.
-/
set_option autoImplicit false
namespace NR15.Cost
open NR53 Real
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

def gateStep (d r g j z : ℕ) : ℕ :=
  if r*g < (j+1)^2 then z
  else if r^cutNum d < (j+1)^denom (d+1) then z else j+1

def gate (d r g : ℕ) := scan 0 (gateStep d r g) r

/-- Width 0 means no tier construction.  Width corresponding to g=1
is the middle band, subject also to the universal depth cap. -/
def selectGate (d r g : ℕ) :=
  if g^8 < r then 0 else gate d r (if g^5 < r then 1 else g)

private theorem power (k : ℕ) : Fixed F (fun n : ℕ => n^k) := by
  induction k with
  | zero => simpa using Fixed.num (F := F) (X := ℕ) 1
  | succ k h => simpa only [pow_succ] using h.times Fixed.var

theorem paid_gate (F : Type) [Field F] [DecidableEq F] (d : ℕ)
    (r g : I → ℕ) {T : I → ℝ} (b : Budget T) (e : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => (r i,g i)) (fun i => gate d (r i) (g i)) T := by
  let v := fun i => scan 0 (gateStep d (r i) (g i))
  apply Paid.loop (s := v) (n := r) b (U := fun _ => 1) (fun _ => le_rfl)
    1 (by simpa using e) Paid.input.fst ((Fixed.num 0).paid _ b)
  let x := Fixed.var (F:=F) (X:=((ℕ × ℕ) × ℕ) × ℕ)
  have j := x.fst.snd.inc (.num 1)
  have r' := x.fst.fst.fst
  have q := (r'.times x.fst.fst.snd).lt (j.seq (power 2))
  have w := (r'.seq (power (cutNum d))).lt (j.seq (power (denom (d+1))))
  exact (Fixed.by_test q x.snd (Fixed.by_test w x.snd j)).paid _ (fun _ => le_rfl)

theorem paid_selectGate (F : Type) [Field F] [DecidableEq F] (d : ℕ)
    (r g : I → ℕ) {T : I → ℝ} (b : Budget T) (e : ∀ i, (r i:ℝ) ≤ T i) :
    Paid F (fun i => (r i,g i)) (fun i => selectGate d (r i) (g i)) T := by
  have x := Fixed.var (F:=F) (X:=ℕ × ℕ)
  have mid := Fixed.by_test ((x.snd.seq (power 5)).lt x.fst) (Fixed.num 1) x.snd
  have a := ((x.fst.pair mid).paid (fun i => (r i,g i)) b).seq
    (paid_gate F d r (fun i => if (g i)^5 < r i then 1 else g i) b e)
  have h := ((x.snd.seq (power 8)).lt x.fst).paid (fun i => (r i,g i)) b
  have f := (Fixed.num (F:=F) 0).paid (fun i => (r i,g i)) b
  exact ((h.pair (f.pair a)).thenFixed
    ((Fixed.var (F:=F) (X:=Bool × ℕ × ℕ)).fst.branch Fixed.var.snd.fst Fixed.var.snd.snd) b).congr
    (fun i => by simp [selectGate])

theorem le_gate {j d r g : ℕ} : j ≤ gate d r g ↔
    j ≤ r ∧ j^2 ≤ r*g ∧ j^denom (d+1) ≤ r^cutNum d := by
  have a (m : ℕ) : j ≤ scan 0 (gateStep d r g) m ↔
      j ≤ m ∧ j^2 ≤ r*g ∧ j^denom (d+1) ≤ r^cutNum d := by
    induction m with
    | zero =>
      rw [scan]
      constructor
      · intro h
        have : j = 0 := by omega
        simp [this,zero_pow (denom_pos (d+1)).ne']
      · exact And.left
    | succ m ih =>
      rw [scan,gateStep]
      split
      next h =>
        rw [ih]
        refine ⟨fun a => ⟨by omega,a.2⟩,fun a => ⟨?_,a.2⟩⟩
        by_contra! w
        exact h.not_ge ((Nat.pow_le_pow_left w 2).trans a.2.1)
      next h =>
        split
        next u =>
          rw [ih]
          refine ⟨fun a => ⟨by omega,a.2⟩,fun a => ⟨?_,a.2⟩⟩
          by_contra! w
          exact u.not_ge ((Nat.pow_le_pow_left w _).trans a.2.2)
        next u =>
          exact ⟨fun a => ⟨a,(Nat.pow_le_pow_left a 2).trans (le_of_not_gt h),
            (Nat.pow_le_pow_left a _).trans (le_of_not_gt u)⟩,And.left⟩
  exact a r

theorem gate_pos {d r g : ℕ} (hr : 0 < r) (hg : 0 < g) : 0 < gate d r g := by
  change 1 ≤ gate d r g
  apply le_gate.mpr
  simp only [one_pow]
  exact ⟨hr,Nat.mul_pos hr hg,Nat.pow_pos hr⟩

theorem le_cut {j d r : ℕ} : (j:ℝ) ≤ (r:ℝ)^cutoff d ↔
    j^denom (d+1) ≤ r^cutNum d := by
  have t : ((r:ℝ)^cutoff d)^denom (d+1) = (r:ℝ)^cutNum d := by
    rw [← rpow_mul_natCast (by positivity),cutoff,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (denom_pos _).ne'),rpow_natCast]
  constructor
  · intro u
    have w := pow_le_pow_left₀ (show 0 ≤ (j:ℝ) by positivity) u (denom (d+1))
    rw [t] at w
    exact_mod_cast w
  · intro u
    by_contra! v
    have w := pow_lt_pow_left₀ v (by positivity) (denom_pos (d+1)).ne'
    rw [t] at w
    exact (not_lt.mpr u) (by exact_mod_cast w)

theorem gate_upper (d r g : ℕ) :
    (gate d r g:ℝ) ≤ √(r:ℝ)*√(g:ℝ) ∧ (gate d r g:ℝ) ≤ (r:ℝ)^cutoff d := by
  obtain ⟨_,s,k⟩ := le_gate.mp (le_refl (gate d r g))
  refine ⟨?_,le_cut.mpr k⟩
  rw [← sqrt_mul (by positivity),le_sqrt (by positivity) (by positivity)]
  exact_mod_cast s

theorem gate_lower (d : ℕ) {r g : ℕ} (hr : 0 < r) (hg : 0 < g) :
    min (√(r:ℝ)*√(g:ℝ)) ((r:ℝ)^cutoff d) ≤ 2*gate d r g := by
  let t := gate d r g
  have h : 0 < t := gate_pos hr hg
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hcut : (r:ℝ)^cutoff d ≤ (r:ℝ) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hr' (cutoff_le d)
  have p : (↑(t+1):ℝ) ≤ 2*gate d r g := by
    exact_mod_cast (show t+1 ≤ 2*gate d r g by change t+1 ≤ 2*t; omega)
  refine le_trans ?_ p
  by_contra! bad
  obtain ⟨z,w⟩ := lt_min_iff.mp bad
  have a : t+1 ≤ r := by exact_mod_cast w.le.trans hcut
  rw [← sqrt_mul (by positivity),Real.lt_sqrt (by positivity)] at z
  have b : (t+1)^2 ≤ r*g := by exact_mod_cast z.le
  exact Nat.not_succ_le_self t (le_gate.mpr ⟨a,b,le_cut.mp w.le⟩)

end NR15.Cost
