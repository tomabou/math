import NR15.Root.Footing

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def workload (n r : ℕ) := 700000*(ticks n+1)*(n*r)
def wages (n r : ℕ) := Engine.time n (workload n r + 1)

variable (g : Scale χ U k x)
include g
theorem quota_bound (p : Function.Injective e) (v : ∀ i, Chain.col x (e i) = χ i) :
    quota K h χ e U k x univ emptyIndex ≤ workload (N I) (R χ) * area x := by
  have a := funds_bound g
  have b := expense_bound g p v
  have c := toll_bound (K:=K) (h:=h) g
  have q := Nat.mul_le_mul_left (mu x) (Nat.pow_le_pow_left (volume_bound g) 2)
  unfold quota workload
  rw [← area_eq g]
  rw [← g.top]
  unfold mu at q ⊢
  unfold each at c
  have j := Nat.mul_le_mul_right (area x) (Nat.add_le_add (Nat.add_le_add a b) c)
  nlinarith only [j,q,Nat.zero_le (area x ^ 2),Nat.zero_le (ticks (Chain.cap x)*area x ^ 2)]

theorem full (p : Now K h e χ δ U k x o univ emptyBank emptyIndex) :
    ∃ z, Build ((x,o),emptyBank) z (wages (N I) (R χ)) ∧ Made K h e χ ∅ z := by
  obtain ⟨z,b,j,w,t,u,m,c⟩ := p.total .start
  have l := Nat.le_of_mul_le_mul_right (c.trans
    (quota_bound (K:=K) (h:=h) g p.env.inj p.env.color)) (area_pos g)
  rw [g.top] at w
  refine ⟨z.2,⟨Engine.time_pos _ (Nat.succ_pos _),z,⟨j,_,w,?_,u,?_⟩,rfl⟩,m⟩
  · simpa [beginBuild,p.len] using t
  rw [wages,show Engine.time (N I) (workload (N I) (R χ)+1) =
    Engine.time (N I) (workload (N I) (R χ)) + Engine.time (N I) 1
      by simp [Engine.time,Nat.mul_add]]
  exact add_le_add (Engine.time_mono _ l) (Engine.time_pos _ Nat.zero_lt_one)

end NR15.Root.DNS.Spine

