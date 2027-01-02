import NR15.Root.Restore

/-! Total credit ignores dormant components with empty queues. -/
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
  {l : Layer} {y : Desk}

theorem small_credit (c : Cell) (f : Mem ℕ) (w n : ℕ) :
    credit n f w c ≤ (16+ticks n)*c.2.2.1 + f c.2.1 := by
  have b : busy c ≤ 16*c.2.2.1 := by rw [busy]; split <;> omega
  have a := Nat.mul_le_mul_left c.2.2.1 (show depth n w ≤ ticks n from Nat.sub_le _ _)
  rw [credit,Nat.add_mul,Nat.mul_comm (ticks _)]
  omega

def charge (x : Stencil F) (μ : Mem ℕ) := Sparse.fee μ (cap x)
def ticket (x : Stencil F) (μ : Mem ℕ) (w : Desk) (j : ℕ) :=
  credit (cap x) (charge x μ) (Forest.size w.1 j) (w.2 j)

theorem Valid.front_cost (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (w : i ∈ rim (edges K δ) A) (y : Desk) (r : Mem ℕ) :
    ticket x μ (graft x l y r) (e i) ≤
      (20+3*ticks (cap x))*unit x μ (e i) := by
  have q := (p.length (rim_sub _ _ w))
  have h₁ : e i ∈ support (front l) := h.scan.1.symm ▸ mem_image_of_mem _ w
  let j := e i
  let f := fresh x (choices x (before l) (front l)) j
  let t := ticks (cap x)
  have b : f.2.2.1 ≤ unit x μ j ∧ charge x μ f.2.1 ≤ 2*unit x μ j*(t+2) := by
    unfold f fresh
    split
    · simp only [charge,Sparse.fee,ite_true]; exact ⟨by unfold j; omega,Nat.zero_le _⟩
    simp only [charge,Sparse.fee,ite_eq_right (Nat.succ_ne_zero _)]
    exact ⟨by unfold unit; omega,Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by unfold unit; omega))⟩
  have u := small_credit f (charge x μ) (Forest.size y.1 j) (cap x)
  have c := (Nat.add_le_add (Nat.mul_le_mul_left (16+t) b.1) b.2)
  unfold ticket graft overlay
  dsimp only
  rw [Stack.spread_on h₁]
  exact (u.trans c).trans_eq (by unfold t j; ring)

theorem Valid.inner_cost (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (w : i ∉ rim (edges K δ) A) (b : Base e (edges K δ) (core (edges K δ) A) y r) :
    ticket x μ (graft x l y r) (e i) ≤
      (16+ticks (cap x))*(queued (next l) r (spool l) y.2 (e i)).2.2.1 := by
  have h₁ : e i ∉ support (front l) := by
    rw [h.scan.1]
    rintro g
    obtain ⟨j,k,v⟩ := mem_image.mp g
    exact w (p.numbered v ▸ k)
  unfold ticket graft overlay
  dsimp only
  rw [Stack.spread_off h₁]
  refine (small_credit ..).trans_eq ?_
  have a : (queued (next l) r (spool l) y.2 (e i)).2.1 = 0 :=
    (flags _).2.trans (by rw [b.rest])
  rw [a]
  simp [charge,Sparse.fee]

theorem Valid.funds (p : Valid K L δ e χ x μ A) (h : At x e (edges K δ) A l)
    (b : Base e (edges K δ) (core (edges K δ) A) y r) :
    vault (cap x) (charge x μ) e r (graft x l y r) ≤
      (36+4*ticks (cap x))*units x μ e (rim (edges K δ) A) := by
  let w := graft x l y r
  let C := (rim (edges K δ) A).image e
  let d := units x μ e (rim (edges K δ) A)
  have u : C ⊆ DNS.names e := image_mono _ (subset_univ _)
  have m : ∑ k ∈ C, ticket x μ w k ≤ (20+3*ticks (cap x))*d := by
    unfold C d units
    rw [sum_image p.numbered.injOn,mul_sum]
    exact sum_le_sum (fun _ t => p.front_cost h t y r)
  let g := queued (next l) r (spool l) y.2
  have t : ∑ k ∈ DNS.names e \ C, ticket x μ w k ≤ (16+ticks (cap x))*d := by
    have a (k) (q : k ∈ DNS.names e \ C) :
        ticket x μ w k ≤ (16+ticks (cap x))*(g k).2.2.1 := by
      obtain ⟨c,t⟩ := mem_sdiff.mp q
      obtain ⟨i,_,rfl⟩ := mem_image.mp c
      exact p.inner_cost h (fun v => t (mem_image_of_mem _ v)) b
    refine (sum_le_sum a).trans ?_
    rw [← mul_sum]
    have e₁ := (p.tape h).2
    have e₂ : ∑ k ∈ DNS.names e, (g k).2.2.1 ≤ (spool l).1 := lengths b.rest
    exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset sdiff_subset).trans
      (e₂.trans ((Nat.le_add_left _ _).trans e₁)))
  change (∑ k ∈ roots e r, ticket x μ w k) ≤ _
  refine (sum_le_sum_of_subset (filter_subset (fun j => r j = j) (DNS.names e))).trans ?_
  rw [← sum_sdiff u]
  exact (Nat.add_le_add t m).trans_eq (by unfold d; ring)

end NR15.Root.DNS.Layers
