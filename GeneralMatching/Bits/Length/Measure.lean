import GeneralMatching.Bits.Length.Input

/-!
# 一回の実行に沿ったビット長

入力長を B、操作数を T として X=max(B+1,T) と置く。ランク 8 の
共通分母の証明から、一項は O(X^9) ビット、列全体は O(X^10) ビットで
足りる。X^10 ≤ (D+1)(B+1)^21 を用いて B だけの上界に移る。
-/
namespace GM.Bits
open WM.Bits (Window Fits Travel cap)
noncomputable section

def scale : ℕ := 4*6^9+3

private theorem encode_list {L : List ℝ} {K : ℕ}
    (p : ∀ x ∈ L, ∃ q : ℚ, (q:ℝ) = x ∧ bitLength q ≤ K) :
    ∃ Z : List ℚ, L = Z.map (fun q : ℚ => (q:ℝ)) ∧
      (∀ q ∈ Z, bitLength q ≤ K) ∧ (Z.map bitLength).sum ≤ Z.length*K := by
  induction L with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons x L ih =>
    obtain ⟨q,rfl,len⟩ := p x List.mem_cons_self
    obtain ⟨Z,rfl,each,total⟩ := ih (fun y hy => p y (List.mem_cons_of_mem _ hy))
    refine ⟨q::Z,rfl,List.forall_mem_cons.mpr ⟨len,each⟩,?_⟩
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- 実際の操作数を使う上界。測定用の列はアルゴリズムの作業領域に保存しない。 -/
theorem measure {B T : ℕ} {L : List ℝ} {w v : Window}
    (p : Travel w v T L) (h : w.t ≤ 2*B) (len : L.length ≤ 3*T) :
    let X := max (B+1) T
    ∃ Z : List ℚ, L = Z.map (fun q : ℚ => (q:ℝ)) ∧
      (∀ q ∈ Z, bitLength q ≤ scale*X^9) ∧
      (Z.map bitLength).sum ≤ 3*scale*X^10 := by
  intro X
  have hB : B+1 ≤ X := le_max_left _ _
  have hT : T ≤ X := le_max_right _ _
  have bound : WM.Bits.size v.t cap ≤ 6^9*X^9 := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by have := p.bound; omega : 2*(v.t+1) ≤ 6*X) 9
  have point (x : ℝ) (hx : x ∈ L) :
      ∃ q : ℚ, (q:ℝ) = x ∧ bitLength q ≤ scale*X^9 := by
    have f := (p.seen x hx).encoded (Nat.mul_le_mul_left 2 bound)
    obtain ⟨q,hq,short⟩ := WM.Near.reduced_bits f
    refine ⟨q,hq,?_⟩
    have : 1 ≤ X^9 := Nat.one_le_pow _ _ (by omega)
    rw [scale,Nat.add_mul,Nat.mul_assoc]
    unfold bitLength
    omega
  obtain ⟨Z,rfl,each,total⟩ := encode_list point
  rw [List.length_map] at len
  refine ⟨Z,rfl,each,total.trans ?_⟩
  apply le_trans (Nat.mul_le_mul_right _ (len.trans (Nat.mul_le_mul_left _ hT)))
  rw [Nat.mul_mul_mul_comm,← pow_succ']

/-- 指数 21/10 の操作数上界を用いた二つの整数次数。 -/
theorem powers {B D T : ℕ} (h : T^10 ≤ D*(B+1)^21) :
    let X := max (B+1) T
    X^9 ≤ (D+1)*(B+1)^19 ∧ X^10 ≤ (D+1)*(B+1)^21 := by
  intro X
  have ten : X^10 ≤ (D+1)*(B+1)^21 := by
    rcases le_total (B+1) T with ht|ht <;> unfold X
    · rw [max_eq_right ht]
      exact h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · rw [max_eq_left ht]
      exact (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 10 ≤ 21)).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  refine ⟨?_,ten⟩
  by_contra! lt
  have bad := Nat.pow_lt_pow_left lt (by decide : 10 ≠ 0)
  rw [← pow_mul,show 9*10 = 10*9 by decide,pow_mul X] at bad
  have c := Nat.pow_le_pow_left ten 9
  rw [mul_pow,← pow_mul (B+1)] at c
  rw [mul_pow,← pow_mul (B+1)] at bad
  exact bad.not_ge (c.trans (Nat.mul_le_mul
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 9 ≤ 10))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 21*9 ≤ 19*10))))

def constant (D : ℕ) := 3*scale*(D+1)

theorem constant_pos (D : ℕ) : 0 < constant D := by unfold constant scale; positivity

theorem uniform {B D T : ℕ} {L : List ℝ} {w v : Window}
    (p : Travel w v T L) (h : w.t ≤ 2*B) (t : T^10 ≤ D*(B+1)^21) (len : L.length ≤ 3*T) :
    ∃ Z : List ℚ, L = Z.map (fun q : ℚ => (q:ℝ)) ∧
      (∀ q ∈ Z, bitLength q ≤ constant D*(B+1)^19) ∧
      (Z.map bitLength).sum ≤ constant D*(B+1)^21 := by
  obtain ⟨Z,eq,each,sum⟩ := measure p h len
  obtain ⟨nine,ten⟩ := powers t
  refine ⟨Z,eq,fun q hq => (each q hq).trans ?_,sum.trans ?_⟩
  · rw [constant,Nat.mul_assoc (3*scale)]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) nine
  · rw [constant,Nat.mul_assoc (3*scale)]
    exact Nat.mul_le_mul_left _ ten

end
end GM.Bits
