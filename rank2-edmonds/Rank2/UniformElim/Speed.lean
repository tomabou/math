import Rank2.UniformElim.Tower

/-! The table construction, elimination and handling of the actual
rectangle have the same exponent. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission

variable {B : Config} {C n N h w t H : ℕ} {f : ℕ → ℕ} {s : ℝ}

theorem resize_ok {E : Engine} (hp : ∀ b, Elim.Correct E.prog.code t N b H)
    (hn : 0 < N) (hd : E.side + E.side ≤ N) (hi : h ≤ E.side) (hj : w ≤ E.side) :
    Elim.Gauss (resize h w E).code (t + 26*(N*N)) N H := by
  have hu := Elim.rectangular_correct (inclusion hi) (inclusion hj) hp hn (by simpa using hd)
  simp only [resize, code_seq, code_pair, code_fst, code_snd, resize_pad _ hi hj,
    resize_trim hj hi, code_arg]
  exact hu

def time (f : ℕ → ℕ) (n : ℕ) :=
  Elim.recurrence f (clock 2 n).val + 26*((4*n)*(4*n))

theorem build_ok (hp : Products B C f) (hn : 0 < n) (hi : h ≤ n) (hj : w ≤ n) :
    let p := build B n h w
    Elim.Gauss p.code (time f n) (4*n) (C*(4*n)) ∧ p.work ≤ 8 * time f n := by
  let d := (clock 2 n).val
  have he : d = Nat.log 2 n + 1 := clock_val le_rfl hn
  have hlo : n ≤ 2^d := by
    rw [he]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hhi : 2^d ≤ 2*n := by
    rw [he,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
  have hd : d ≤ n := by
    rw [he]
    exact Nat.log_lt_of_lt_pow hn.ne' Nat.lt_two_pow_self
  have hclock : (clock 2 n).work ≤ (3*2+6)*(d+1) := grow_work ..
  let E := tower B d
  have hE : E.side = 2^d := dyadic_size B d
  have ha := dyadic_ok hp d (show 2^d ≤ 4*n by omega)
  have hn' : 0 < 4*n := by omega
  have h₀ := resize_ok (fun b => (ha b).1) hn' (by rw [hE]; omega)
    (hi.trans (hlo.trans hE.ge)) (hj.trans (hlo.trans hE.ge))
  simp only [build, code_charge]
  refine ⟨h₀,?_⟩
  have hb := resize_work (h := h) (w := w) E hn' (by omega) (by omega) (by omega)
  have hg : E.prog.work ≤ 8 * Elim.recurrence f d := (ha 0).2
  have hh := Nat.le_mul_of_pos_right (4*n) hn'
  change (resize h w E).work + ((clock 2 n).work + 4) ≤
    8*(Elim.recurrence f d+26*((4*n)*(4*n)))
  omega

theorem of_square (hs : 2 < s) (hp : UniformMM.Solves B C 1 1 1 s) :
    ∃ D : ℝ, 0 < D ∧ Solves B C D s := by
  obtain ⟨f,hf,hw⟩ := products_of_square hp
  obtain ⟨D,hD,hd⟩ := Elim.recurrence_bound hs hw
  refine ⟨9*(D*(2:ℝ)^s + 416),by positivity,?_⟩
  intro n hn h w hi hj
  obtain ⟨hu,hb⟩ := build_ok hf hn hi hj
  refine ⟨time f n,hu,?_⟩
  let t := (clock 2 n).val
  have ht : 2^t ≤ 2*n := by
    rw [show t = Nat.log 2 n + 1 from clock_val le_rfl hn,pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ hn.ne')
  have ht' : ((2:ℝ)^t)^s ≤ ((2:ℝ)*n)^s :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast ht) (by linarith)
  rw [Real.mul_rpow (by positivity) (by positivity)] at ht'
  have hprice : (time f n:ℝ) ≤ (D*(2:ℝ)^s+416)*(n:ℝ)^s := by
    unfold time
    push_cast
    linarith [(hd t).trans (mul_le_mul_of_nonneg_left ht' hD.le),Elim.square_le hn hs.le]
  calc
    _ ≤ ((9*time f n:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
    _ ≤ _ := by push_cast; linarith

end Rank2.UniformElim
