import Rank2.UniformElim.Prefer
import Rank2.UniformElim.Speed

/-! The same ordered projectors after returning to the original rectangle. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM UniformMM.Emission Elim Run

variable {h w N b n H t C : ℕ} {B : Config} {s : ℝ}
  {K : Type} [Field K] [DecidableEq K]

theorem prefer_resize {E : Engine} (hp : Prefers E.prog N (b+2))
    (hc : Correct E.prog.code t N (b+2) H)
    (hn : 0 < N) (hd : E.side + E.side ≤ N) (hi : h ≤ E.side) (hj : w ≤ E.side)
    {g : Gauge K} {M : Matrix (Fin h) (Fin w) K} (hm : Small g b M) :
    Priority M (((resize h w E).code.run (height g) M).val.2) := by
  let u := inclusion hi
  let v := inclusion hj
  have hM := Origin.init (by simpa using hd :
    Fintype.card (Fin E.side) + Fintype.card (Fin E.side) ≤ N) (pad_small u v hm)
  obtain ⟨r,P,hr,_⟩ := hc _ g _ hM
  have pref := hp.result hM hr
  have hi' : Fintype.card (Fin h) ≤ N := by rw [Fintype.card_fin]; omega
  have hj' : Fintype.card (Fin w) ≤ N := by rw [Fintype.card_fin]; omega
  obtain ⟨d,hd'⟩ := hm.panel hi' hj'
  have ha : Reads g Code.arg M M 0 (vol N b + 2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hu := (MM.pad_meets u v ha hd').1
  have hv := Code.getRows_meets g P v u hn hj' hi'
  have hr₀ : Meets ((Code.fst : Code (Elim.Answer (Fin E.side) (Fin E.side)) _).run
      (height g) (r,P)) r 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr₁ : Meets ((Code.snd : Code (Elim.Answer (Fin E.side) (Fin E.side)) _).run
      (height g) (r,P)) P 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have he : ((resize h w E).code.run (height g) M).val = (r,P.submatrix v u) := by
    simp only [resize, code_seq, code_pair, code_fst, code_snd, resize_pad _ hi hj,
      resize_trim hj hi, code_arg]
    exact (Code.seq_meets (Code.seq_meets hu hr)
      (Code.pair_meets hr₀ (Code.seq_meets hr₁ hv))).1
  rw [he]
  exact pref.trim

theorem build_priority (hp : UniformMM.Solves B C 1 1 1 s) (hn : 0 < n)
    (hi : h ≤ n) (hj : w ≤ n) (M : Matrix (Fin h) (Fin w) K) (f : K → ℕ) :
    Priority M (((build B n h w).code.run f M).val.2) := by
  obtain ⟨v,hv,_⟩ := products_of_square hp
  let d := (clock 2 n).val
  have hd : d = Nat.log 2 n + 1 := clock_val le_rfl hn
  have hlo : n ≤ 2^d := by
    rw [hd]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hhi : 2^d ≤ 2*n := by
    rw [hd,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hn.ne')
  let E := tower B d
  have hE : E.side = 2^d := dyadic_size B d
  have hN : 2^d ≤ 4*n := by omega
  have ha := prefer_tower hv d hN (0+2)
  have hb := (dyadic_ok hv d hN (0+2)).1
  have hM : Small (none : Gauge K) 0 M := fun _ _ => le_rfl
  have h₀ := prefer_resize (b := 0) ha hb (by omega) (by rw [hE]; omega)
    (hi.trans (hlo.trans hE.ge)) (hj.trans (hlo.trans hE.ge)) hM
  rw [(Code.run_same (build B n h w).code f (height (none : Gauge K)) M).1]
  simp only [build, code_charge]
  exact h₀

end Rank2.UniformElim
