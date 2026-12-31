import Rank2.Strips
import Rank2.Integral

/-! Applying square multiplication to a family of thin strips in
either order. The height allowance depends only on the short side. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.MM
open Matrix Run Code

variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S] {b c n k u w H : ℕ}
  {D e ε : ℝ}

def Skinny (e : ℝ) :=
  ∃ (C : ℕ) (D : ℝ), 0 < D ∧ ∀ n u : ℕ, 0 < n → n ≤ u →
    ∀ (I J S : Type) [Fintype I] [Fintype J] [Fintype S],
      Fintype.card I ≤ u → Fintype.card J ≤ n → Fintype.card S ≤ n →
      ∃ (p : Product I J S) (q : Product J I S) (w : ℕ),
        Valid p w (C*n) ∧ Valid q w (C*n) ∧ (w:ℝ) ≤ D*u*(n:ℝ)^e

theorem strip_valid {p : Product (Fin n) J S} (hp : Valid p w H) (hn : 0 < n)
    (hnu : n ≤ u) (hi : Fintype.card I ≤ u) (hj : Fintype.card J ≤ n)
    (hs : Fintype.card S ≤ n) (hk : u ≤ k*n) (hk' : k*n ≤ 2*u) :
    ∃ (m : Product I J S) (q : Product J I S),
      Valid m (k*w+120*(u*n)) H ∧ Valid q (k*w+120*(u*n)) H := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=I) (β:=Fin k × Fin n)
    (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; exact hi.trans hk)
  have hm := valid_pad f (Function.Embedding.refl J) (Function.Embedding.refl S) (pieces_ok hp k)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hm
  have hq := swap_ok hm
  have hu : u ≤ u*n := Nat.le_mul_of_pos_right _ hn
  have hu' : n ≤ u*n := hnu.trans hu
  have h₀ := matCost_le (Nat.mul_le_mul hk' hs)
    (hk'.trans (Nat.le_mul_of_pos_right _ hn))
  have h₁ := matCost_le (Nat.mul_le_mul (hs.trans hnu) hj) (hs.trans hu')
  have h₂ := matCost_le (Nat.mul_le_mul hi hj) (hi.trans hu)
  have h₃ := matCost_le (Nat.mul_le_mul hi hs) (hi.trans hu)
  have h₄ := matCost_le ((Nat.mul_le_mul hj hi).trans_eq (Nat.mul_comm n u)) (hj.trans hu')
  have h₅ := Nat.le_mul_of_pos_right k hn
  rw [mul_assoc 2 u n] at h₀
  simp only [Nat.mul_add k,← Nat.mul_assoc] at hm hq
  exact ⟨_,_,hm.weaken (by omega) le_rfl,hq.weaken (by omega) le_rfl⟩

theorem strip_bound (he : 1 ≤ e) (hD : 0 < D) (hn : 0 < n) (hk : k*n ≤ 2*u)
    (hw : (w:ℝ) ≤ D*(n:ℝ)^(e+1)) :
    ((k*w+120*(u*n):ℕ):ℝ) ≤ (2*D+120)*u*(n:ℝ)^e := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (n:ℝ) ≤ (n:ℝ)^e := by
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n:ℝ) by exact_mod_cast hn) he
  rw [Real.rpow_add hn',Real.rpow_one] at hw
  have hl : (k:ℝ)*n ≤ 2*u := by exact_mod_cast hk
  push_cast
  calc
    _ ≤ (k:ℝ)*(D*((n:ℝ)^e*n))+120*(u*(n:ℝ)^e) := by gcongr
    _ = (k*n:ℝ)*D*(n:ℝ)^e+120*(u*(n:ℝ)^e) := by ring
    _ ≤ (2*u:ℝ)*D*(n:ℝ)^e+120*(u*(n:ℝ)^e) := by gcongr
    _ = _ := by ring

theorem skinny (hε : 0 < ε) : Skinny (5/4+ε) := by
  obtain ⟨C,hC,hp⟩ := square hε
  refine ⟨C,2*C+120,by positivity,?_⟩
  intro n u hn hnu I J S _ _ _ hi hj hs
  have he : side n 1 = n := by simp [side]
  have h := hp n hn (Fin n) J S
  rw [he,Fintype.card_fin] at h
  obtain ⟨p,w,hp,hw⟩ := h le_rfl hj hs
  let k := u/n+1
  have hk : u ≤ k*n := by
    rw [show k = u/n+1 from rfl,Nat.add_mul,one_mul,Nat.mul_comm (u/n)]
    have := Nat.mod_add_div u n
    have := Nat.mod_lt u hn
    omega
  have hk' : k*n ≤ 2*u := by
    rw [show k = u/n+1 from rfl,Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self u n
    omega
  obtain ⟨p',q',hp',hq'⟩ := strip_valid hp hn hnu hi hj hs hk hk'
  rw [show 9/4+ε = 5/4+ε+1 by ring] at hw
  exact ⟨p',q',_,hp',hq',strip_bound (by linarith) (by positivity) hn hk' hw⟩

end Rank2.MM
