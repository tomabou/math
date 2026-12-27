import GeneralMatching.Param.Cover

/-!
一変数の一次式を k 本比較したときの符号列は高々 2k+1 通り。
傾きが負のものだけ符号の順を逆にすれば、順序値の和で全符号を区別できる。
-/
namespace GM.Param
open Finset
open Directed (Weight)
noncomputable section

def sign (v : Weight) := if toLex v < 0 then 0 else if toLex v = 0 then 1 else (2:ℕ)

theorem sign_le (v : Weight) : sign v ≤ 2 := by unfold sign; split_ifs <;> omega

theorem sign_mono {v w : Weight} (h : toLex v ≤ toLex w) : sign v ≤ sign w := by
  unfold sign
  split_ifs <;> first | decide | order

theorem sign_zero {v : Weight} : sign v = 1 ↔ v = 0 := by
  unfold sign
  have e : toLex v = 0 ↔ v = 0 := toLex.injective.eq_iff
  split_ifs <;> simp_all
  intro hv; subst v; simp_all

theorem sign_pos {v : Weight} : sign v = 2 ↔ 0 < toLex v := by
  unfold sign
  split_ifs <;> simp <;> order

variable {T ι : Type} {s : T → ℝ} {S : Set T} {f : T → Weight}

theorem LinearOn.orient (h : LinearOn s S f) :
    ∃ g : T → ℕ, (∀ u, g u ≤ 2) ∧
      (∀ u ∈ S, ∀ v ∈ S, s u ≤ s v → g u ≤ g v) ∧
      (∀ u v, g u = g v → sign (f u) = sign (f v)) := by
  obtain ⟨c,b,h⟩ := h
  have hle (u) (hu : u ∈ S) (v) (hv : v ∈ S) (le : b*s u ≤ b*s v) :
      sign (f u) ≤ sign (f v) := by
    apply sign_mono
    rw [h u hu,h v hv,toLex_add,toLex_add]
    exact add_le_add le_rfl (Prod.Lex.le_iff.mpr (.inr ⟨rfl,le⟩))
  rcases le_total 0 b with hb|hb
  · exact ⟨fun u => sign (f u),fun _ => sign_le _,fun u hu v hv e =>
      hle _ hu _ hv (mul_le_mul_of_nonneg_left e hb),fun _ _ e => e⟩
  · refine ⟨fun u => 2 - sign (f u),fun _ => Nat.sub_le ..,?_,?_⟩
    · intro u hu v hv le
      exact Nat.sub_le_sub_left (hle _ hv _ hu (mul_le_mul_of_nonpos_left le hb)) _
    · intro u v eq
      dsimp only at eq
      have := sign_le (f u)
      have := sign_le (f v)
      omega

theorem signs {I : Finset ι} {z : ι → T → Weight} (h : ∀ i ∈ I, LinearOn s S (z i)) :
    Cover S (2*I.card+1) (fun U => ∀ i ∈ I, Fixed U (fun u => sign (z i u))) := by
  classical
  choose! g hg using fun i hi => (h i hi).orient
  apply Cover.classify (fun u => ∑ i ∈ I, g i u)
  · intro u _
    have hs := sum_le_card_nsmul I (fun i => g i u) 2 (fun i hi => (hg _ hi).1 u)
    simpa [Nat.mul_comm] using Nat.lt_succ_of_le hs
  · intro U sub _ fixed i hi u hu v hv
    apply (hg i hi).2.2 u v
    have inc (u) (hu : u ∈ U) (v) (hv : v ∈ U) (le : s u ≤ s v) :
        g i u = g i v := by
      apply (sum_eq_sum_iff_of_le (s:=I) (f:=fun j => g j u) (g:=fun j => g j v)
        (fun j hj => (hg j hj).2.1 u (sub hu) v (sub hv) le)).mp (fixed _ hu _ hv) i hi
    exact (le_total (s u) (s v)).elim (inc u hu v hv) (fun le => (inc v hv u hu le).symm)

theorem Fixed.zero (h : Fixed S (fun u => sign (f u))) {u v : T} (hu : u ∈ S) (hv : v ∈ S) :
    f u = 0 ↔ f v = 0 := by rw [← sign_zero,← sign_zero,show sign (f u) = _ from h u hu v hv]

theorem Fixed.positive (h : Fixed S (fun u => sign (f u))) {u v : T} (hu : u ∈ S) (hv : v ∈ S) :
    0 < toLex (f u) ↔ 0 < toLex (f v) := by
  rw [← sign_pos,← sign_pos,show sign (f u) = _ from h u hu v hv]

end
end GM.Param
