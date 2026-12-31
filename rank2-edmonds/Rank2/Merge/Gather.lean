import Rank2.Merge.Tree

/-! Simultaneous merge on arbitrary shapes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Merge
open Matrix Transfer Run

variable {K : Type} [Field K] {d c r s u w h b : ℕ} {g : Gauge K}
variable {n t k v m l : ℕ} {ε : ℝ}
open Internal Polynomial Code
variable {P : ℕ[X]} {a : Chart s c u r K} {z : Fin d → K} {x y : Fin s → K}
variable {M : ℕ} {Q : ℕ[X]}

def Gathers (p : Proc d t s c u r) (w M : ℕ) (P : ℕ[X]) :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b h : ℕ)
    (z : Fin d → K) (a : Fin t → Chart s c u r K),
    Stage.Alphabet g b z → (∀ i, Good g h (a i)) →
    ∃ y, Meets (p.run (height g) (z,a)) y w (P.eval (b+h+t+M)) ∧
      (∀ j, y j ∈ Set.range z) ∧ ∀ i, Holds (a i) y

def scale (c r : ℕ) := 2*(1+c)+(r+1)*(r+1)

def bound (c r : ℕ) (P Q : ℕ[X]) : ℕ[X] :=
  let m := C (scale c r)*X
  let h := P.comp (X+X+m)
  h+P.comp (X+h+m)+Q.comp (X+h+X+X)

theorem budget_le (c r : ℕ) (P Q : ℕ[X]) (b h t : ℕ) (hu : u ≤ M) :
    budget P Q (scale c r*M) t u b (P.eval (b+h+scale c r*M)) ≤
      (bound c r P Q).eval (b+h+t+M) := by
  let a := b+h+t+M
  have h₁ : scale c r*M ≤ scale c r*a := Nat.mul_le_mul_left _ (by unfold a; omega)
  have hp := eval_mono P (by unfold a at h₁ ⊢; omega : b+h+scale c r*M ≤ a+a+scale c r*a)
  unfold budget
  simp only [bound,eval_add,eval_comp,eval_X,eval_mul,eval_C]
  dsimp only [a] at hp h₁
  exact Nat.add_le_add (Nat.add_le_add hp (eval_mono P (by omega))) (eval_mono Q (by omega))

theorem gather (c r : ℕ) (hε : 0 < ε) :
    ∃ (l : ℕ) (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ d t s u M : ℕ,
      l*space t u ≤ d → width s ≤ M → width u ≤ M →
      ∃ (p : Proc d t s c u r) (w : ℕ), Gathers p w M P ∧
        (w:ℝ) ≤ D*((width t:ℝ)*M)^(1+ε)*(width s:ℝ)^(5/4+ε) := by
  obtain ⟨D,P,hD,hf⟩ := kits c r hε
  obtain ⟨l,V,Q,hV,he⟩ := endpoints r c hε
  have hx : 1 < 5/4+ε := by linarith
  obtain ⟨U,hU,ht⟩ := tree hε hx hD hV hf
  have hc : 0 < scale c r := by unfold scale; positivity
  refine ⟨l,U*(scale c r:ℝ)^(1+ε)*2^(5/4+ε),bound c r P Q,by positivity,?_⟩
  intro d t s u M hd hs hu
  have hm := Nat.le_mul_of_pos_left M hc
  have hj : Fintype.card (Slot u r) ≤ scale c r*M := by
    rw [card_slots,mul_comm u]
    exact Nat.mul_le_mul (by unfold scale; omega) (by unfold width at hu; omega)
  have hs' : 0 < width s := by unfold width; omega
  obtain ⟨n,hn,hln,hhn⟩ := Fast.pad (width s) hs'
  have h₀ : s ≤ n := by unfold width at hln; omega
  have hnm : (1+c)*n ≤ scale c r*M := by
    have hh := Nat.mul_le_mul_left (1+c) (hhn.trans (Nat.mul_le_mul_left 2 hs))
    rw [← Nat.mul_assoc,Nat.mul_comm (1+c) 2] at hh
    exact hh.trans (Nat.mul_le_mul_right _ (by unfold scale; omega))
  have hn₀ := Nat.mul_pos (show 0 < 1+c by omega) hn.pos
  obtain ⟨p,w,hp,hw⟩ := ht d t u _ Q (hu.trans hm) hj (he d t u hd) n hn _ h₀ hnm
  refine ⟨p,w,?_,hw.trans ?_⟩
  · intro K _ _ g b h z a hz ha
    have hr (j) := ready_bound hf hn₀ hnm (card_block h₀) hj hz (ha j)
    obtain ⟨y,hy,hyz,hh⟩ := hp K g b _ z a hz hr
    exact ⟨y,hy.weaken le_rfl (budget_le _ _ _ _ _ _ _ (by unfold width at hu; omega)),hyz,hh⟩
  · rw [Nat.cast_mul,mul_left_comm (width t:ℝ),Real.mul_rpow (by positivity) (by positivity)]
    have hh := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ n)
      (show (n:ℝ) ≤ 2*(width s:ℝ) by exact_mod_cast hhn) (by linarith : 0 ≤ 5/4+ε)
    rw [Real.mul_rpow (by positivity) (by positivity)] at hh
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh hU.le) (by positivity))
    exact le_of_eq (by ring)

end Rank2.Merge
