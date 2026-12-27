import GeneralMatching.Twin.Code

/-! 補題 8 への接続。符号付き二弧を作っても各費用の傾きの上界は変わらない。 -/
namespace GM.Twin
open WM Directed Param
noncomputable section

variable {T : Type} {s : T → ℝ} {S : Set T} {l : T → Clauses} {q : ℕ} {d : Objective}
    {a : T → Result}

def Varies (s : T → ℝ) (S : Set T) (l : T → Clauses) :=
  ∀ u ∈ S, ∀ i ∈ l u, ∃ n : ℤ, |n| ≤ 1 ∧ ∀ v ∈ S,
    ∃ j ∈ l v, lhs j = lhs i ∧ rhs j = rhs i ∧ bound j = bound i + rise n (s v-s u)

theorem Varies.transport (h : Varies s S l) :
    Param.Varies s S (fun u => arcs (l u)) := by
  intro u hu i hi
  rcases mem_arcs.mp hi with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · obtain ⟨n,lim,sp⟩ := h _ hu _ he
    refine ⟨n,lim,fun v hv => ?_⟩
    obtain ⟨j,hj,p,r,eq⟩ := sp _ hv
    exact ⟨left j,left_mem hj,congrArg index p,congrArg (index ∘ flip) r,eq⟩
  · obtain ⟨n,lim,sp⟩ := h _ hu _ he
    refine ⟨n,lim,fun v hv => ?_⟩
    obtain ⟨j,hj,p,r,eq⟩ := sp _ hv
    exact ⟨right j,right_mem hj,congrArg index r,congrArg (index ∘ flip) p,eq⟩

theorem linear_prices (h : ∀ u ∈ S, Answer q d (l u) (a u)) (varies : Varies s S l) :
    Cover S (count (2*q) * count (room (2*q)))
      (fun U => ∀ i < q, LinearOn s U (fun u => raw (price (a u)) i)) := by
  have cover := Param.prices (fun u hu => (h u hu).canonical) varies.transport
  apply cover.implies
  intro U _ _ prices i hi
  have a₀ := prices _ (index_lt (i:=plus i) hi)
  have a₁ := prices _ (index_lt (i:=minus i) hi)
  apply ((a₀.sub a₁).scale (1/2)).congr
  intro u _
  simp [raw,halves,div_eq_mul_inv,mul_comm]

end
end GM.Twin
