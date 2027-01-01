module

public import Delta.Spectrum

/-! Expanding the matrix representation of a scalar. Even testing a mask
for emptiness uses individual comparisons. -/
@[expose] public section

namespace Delta
namespace SplitField
open Matrix View
noncomputable section

def box (l : ℕ) := (l+1)^4
def overhead (l : ℕ) := 100*box l

variable {F W : Type*} [Field F] {Γ : View W F} {l : ℕ}
    {A B : W → Sq F l}

theorem area (l : ℕ) : l*l ≤ box l := by unfold box; nlinarith [Nat.zero_le (l^3),Nat.zero_le (l^4)]
theorem cube (l : ℕ) : l*l*l ≤ box l := by unfold box; nlinarith [Nat.zero_le (l^4)]

theorem product (ha : Γ.Mat A) (hb : Γ.Mat B) :
    BuildMat raw Γ (2*box l) fun w => A w * B w := by
  refine (school ha hb).weaken ?_
  simp only [Fintype.card_fin]
  linarith only [cube l]

theorem plus (ha : Γ.Mat A) (hb : Γ.Mat B) :
    BuildMat raw Γ (box l) fun w => A w + B w := by
  refine (matrix (n := 1) (fun i j => (ha i j).plus (hb i j))).weaken ?_
  simpa using area l

theorem minus (ha : Γ.Mat A) (hb : Γ.Mat B) :
    BuildMat raw Γ (box l) fun w => A w - B w := by
  refine (matrix (n := 1) (fun i j => (ha i j).minus (hb i j))).weaken ?_
  simpa using area l

theorem scalar {x : W → F} (h : Γ.Has x) : Γ.Mat fun w => diagonal (n := Fin l) (fun _ => x w) := by
  intro i j
  by_cases he : i = j
  · exact h.congr fun w _ => by simp [he]
  · exact Γ.zero.congr fun w _ => by simp [he]

theorem is_zero (ha : Γ.Mat A) :
    Plan raw Γ (box l) fun Δ =>
      (∀ w, Δ.live w → A w = 0) ∨ (∀ w, Δ.live w → A w ≠ 0) := by
  have h := Plan.search (r := raw) (f := cells A) (fun i => ha i.1 i.2)
  rw [Fintype.card_prod,Fintype.card_fin] at h
  refine (h.weaken (area l)).post ?_
  rintro Δ _ (⟨⟨i,j⟩,hh⟩|hh)
  · exact .inr fun w hw h₀ => hh w hw (by simp [cells,h₀])
  · exact .inl fun w hw => Matrix.ext fun i j => hh (i,j) w hw

theorem generalized (ha : Γ.Mat A) :
    Plan raw Γ (40*box l) fun Δ =>
      ∃ L : W → Sq F l, Δ.Mat L ∧ ∀ w, Δ.live w → A w * L w * A w = A w := by
  have h := (profile A 0 ha (show Fintype.card (Fin l) ≤ (cubic l).limit by simp [cubic])
    (m := l) (by simp) (by simp)).lower (square_cubic F l) (fun _ _ e z => z.mono e)
  have hh : Nat.clog 2 l ≤ l := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have cost : profCost (cubic l) l (Fintype.card (Fin l)) ≤ 40*box l := by
    rw [Fintype.card_fin]
    unfold profCost cubic box
    dsimp
    calc
      _ ≤ 20*(2*(l+1))*(l+1)*(l+1)*(l+1) := by gcongr <;> omega
      _ = _ := by ring
  exact (h.weaken cost).post fun _ _ ⟨_,L,hL,v⟩ => ⟨L,hL,fun w hw => (v w hw).project⟩

theorem reciprocal (ha : Γ.Mat A) :
    Plan raw Γ (48*box l) fun Δ =>
      ∃ L : W → Sq F l, Δ.Mat (fun w => A w * L w * A w) ∧
        ∀ w, Δ.live w → (A w)^3 * L w * (A w)^3 = (A w)^3 := by
  rw [show 48*box l = 2*box l+(2*box l+(40*box l+(2*box l+2*box l))) by ring]
  refine (product ha ha).bind ?_
  intro Δ d a₂
  refine (product a₂ (ha.mono d)).bind ?_
  intro Λ e a₃
  refine (generalized a₃).bind ?_
  rintro Θ f ⟨L,hL,h⟩
  have a := ha.mono ((d.trans e).trans f)
  refine (product a hL).bind ?_
  intro Ξ g h₁
  refine (product h₁ (a.mono g)).post fun _ i h₂ => ⟨L,h₂,?_⟩
  intro w hw
  simpa only [show (3:ℕ) = 2+1 by rfl,pow_succ,pow_zero,one_mul] using h w ((g.trans i).1 w hw)

end
end SplitField
end Delta
