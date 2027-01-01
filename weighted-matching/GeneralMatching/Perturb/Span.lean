import GeneralMatching.Isolation
import GeneralMatching.Forest.Contract

/-!
一座標ずつの再抽選で同じ観測値を再現できると、そこで満たす同次線形条件は
全ての実数ベクトルで成立する。乱数を並べた整数やベクトルの比較は計算しない。
-/
namespace GM
open Finset Function
noncomputable section

namespace Coins
variable {Q : Graph}

def sample (x : Draw Q) (i : ℕ) : ℝ :=
  if hi : i < 2*Q.n+Q.m then drawValue x ⟨i,hi⟩ else 0

theorem sample_at (x : Draw Q) (i : Slots Q) : sample x i = drawValue x i := dif_pos i.isLt

theorem sample_pos (x : Draw Q) {i : ℕ} (hi : i < 2*Q.n+Q.m) :
    0 < sample x i := by
  rw [sample,dif_pos hi]
  exact zero_lt_one.trans_le (draw_bounds _ _).1

theorem sample_other (x : Draw Q) (i : Slots Q) (u : Word Q) {j : ℕ} (ne : j ≠ i) :
    sample (update x i u) j = sample x j := by
  unfold sample drawValue
  split
  · rename_i hj
    rw [update_of_ne (show (⟨j,hj⟩ : Slots Q) ≠ i from fun h => ne (congrArg Fin.val h))]
  · rfl

def amount (u : Word Q) := ((wordValue u).val:ℝ)+1
theorem sample_update (x : Draw Q) (i : Slots Q) (u : Word Q) :
    sample (update x i u) i = amount u := by
  rw [sample_at,drawValue,update_self]; rfl

theorem sample_ne (x : Draw Q) (i : Slots Q) (u : Word Q) (ne : u ≠ x i) :
    sample (update x i u) i - sample x i ≠ 0 := by
  rw [sample_update,sample_at,sub_ne_zero,amount,drawValue]
  exact fun h => ne (word_injective Q (Fin.ext (Nat.cast_injective (add_right_cancel h))))

end Coins

namespace Isolation
open Coins
variable {Q : Graph} {O : Type}

/-- The closure operation suffices to prove the statement by adjoining
one nonzero coordinate. The property may ignore positions outside the table. -/
theorem span {obs : Draw Q → O} {x : Draw Q} {P : (ℕ → ℝ) → Prop}
    (h : ¬∃ i, UniqueAt obs x i)
    (agree : ∀ y, obs y = obs x → P (sample y))
    (zero : P 0)
    (combine : ∀ a b c, P a → P b → P c → ∀ k : ℝ, P (fun j => a j + k*(b j-c j)))
    (congr : ∀ f g, P f → (∀ i < 2*Q.n+Q.m, f i = g i) → P g)
    (r : ℕ → ℝ) : P r := by
  have prop (S : Nodes) (hs : S ⊆ range (2*Q.n+Q.m)) : P (slice S r) := by
    induction S using Finset.induction_on with
    | empty => simpa [slice] using zero
    | @insert j S hj ih =>
      let i : Slots Q := ⟨j,mem_range.mp (hs (mem_insert_self ..))⟩
      have hn : ¬UniqueAt obs x i := fun hu => h ⟨i,hu⟩
      unfold UniqueAt at hn
      push_neg at hn
      obtain ⟨u,eu,ne⟩ := hn
      have p := combine _ _ _ (ih ((subset_insert ..).trans hs)) (agree _ eu)
        (agree x rfl) (r j / (sample (update x i u) j-sample x j))
      refine congr _ _ p ?_
      intro v _
      by_cases e : v = j
      · subst v
        have nz : sample (update x i u) j-sample x j ≠ 0 := sample_ne x i u ne
        simp [slice,hj,div_mul_cancel₀ _ nz]
      · rw [sample_other x i u (show v ≠ i from e),sub_self,mul_zero,add_zero]
        simp [slice,e]
  exact congr _ _ (prop _ Subset.rfl) (fun _ hv => if_pos (mem_range.mpr hv))

end Isolation

namespace Represent
variable {g : Ends} {E : Nodes} {a b c : ℕ → ℝ}

theorem zero (g : Ends) (E : Nodes) : Represent g E 0 := ⟨0,by simp⟩

theorem congr (h : Represent g E a) (he : ∀ e ∈ E, a e = b e) : Represent g E b := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun e hi => (hp _ hi).trans (he _ hi)⟩

theorem add (h : Represent g E a) (k : Represent g E b) :
    Represent g E (fun e => a e + b e) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨fun i => p i + q i,fun e he => ?_⟩
  dsimp only
  rw [←hp _ he,←hq _ he]; abel

theorem combine (ha : Represent g E a) (hb : Represent g E b) (hc : Represent g E c) (r : ℝ) :
    Represent g E (fun e => a e + r*(b e-c e)) := by
  apply ha.add
  obtain ⟨p,hp⟩ := hb
  obtain ⟨q,hq⟩ := hc
  refine ⟨fun i => r*(p i-q i),fun e he => ?_⟩
  dsimp only
  rw [←hp _ he,←hq _ he,←mul_add]
  congr 1
  abel

end Represent
end
end GM
