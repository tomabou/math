import NR15.Root.SurfaceCost

/-! Completeness of the sparse search with a linear number
of control steps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}

set_option maxHeartbeats 280000
theorem Valid.walk {A : Finset I} {w : Wave} (p : Valid K L δ e χ x μ A)
    (h : Live e (edges K δ) A w) (g : A ≠ univ) (q : units x μ e A ≤ limit (cap x))
    (s : StackTrace) :
    ∃ z b k, Walk step (call (env x e) s w) z b k ∧
      Returned K L δ e (env x e) s A z ∧ k ≤ 2*A.card+1 ∧ b ≤ full (cap x) (units x μ e A) := by
  induction A using Finset.strongInductionOn generalizing w s with
  | _ A ih =>
  by_cases a : w.2.2.1 = 0
  · exact ⟨_,_,_,.one (step_turn a),p.final h g a,by omega,
      le_add_of_nonneg_right (mul_nonneg (by positivity) (zero_le_one.trans (rate_pos ..)))⟩
  let R := rim (edges K δ) A
  let C := core (edges K δ) A
  let l := Layers.save x w
  let w' := Layers.advance x w
  have u : 0 < R.card := by
    rw [← card_image_of_injective _ p.numbered,← h.front.2]; omega
  have v : C.card < A.card := by
    have z : R.card ≤ A.card := card_le_card (rim_sub _ _)
    rw [show C = A \ R from rfl,card_sdiff_of_subset (rim_sub ..)]
    change A.card - R.card < A.card
    omega
  have t : units x μ e C + units x μ e R = units x μ e A := part_units .. 
  have y := accumulate (n:=cap x) (u.trans_le (units_card x μ e R)) t
  have d : Walk step (call (env x e) s w) (call (env x e) (push s l) w')
      (rate (cap x) (units x μ e R)) 1 :=
    .one (step_go (c:=env x e) (s:=s) (w:=w) (v:=(l,w')) a (rate_pos (cap x) (units x μ e R)) (p.down h))
  have sub : C ⊂ A := ⟨core_sub ..,fun y => (not_le.mpr v) (card_le_card y)⟩
  obtain ⟨z,b,k,r₀,m,n₁,t₁⟩ := ih C sub (p.sub (core_sub ..))
    (p.advance h) (fun y => g (Subset.antisymm (subset_univ _) (y ▸ core_sub _ _)))
    (by omega) (push s l)
  rcases m with u₁|⟨m,t₂,y₂,r₂,h₂,rfl,f₂⟩
  · refine ⟨z,_,_,d.trans r₀,Or.inl u₁,by omega,?_⟩
    exact (add_le_add le_rfl (t₁.trans (le_add_of_nonneg_right
      (zero_le_one.trans (rate_pos ..))))).trans y
  obtain ⟨v₁,f₁,s₁,c,u₂,b₁,j₁⟩ := p.sweep (p.save h) f₂ q
  have l₂ := step_back (c:=env x e) (v:=v₁) (y:=y₂) h₂ (rate_pos ..) c
  refine ⟨_,_,_,d.trans (r₀.trans (.one l₂)),p.ret h₂ m u₂ b₁ j₁,by omega,?_⟩
  exact (add_le_add le_rfl (add_le_add t₁ le_rfl)).trans y


end NR15.Root.DNS.Layers
