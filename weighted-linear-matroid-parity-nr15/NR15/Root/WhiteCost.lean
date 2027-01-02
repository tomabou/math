import NR15.Root.WhiteProbe

/-! One-disagreement trials share the heavy-chain bank. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}

def each (n : ℕ) := 2+4*ticks n

theorem checked (p : Prepared K L e χ U k x δ) (h : banks x U d r) (i j : I) :
    ∃ y : Out, ∃ t b, Check ((x,d),e i,e j) y (Engine.time (Chain.cap x) b) ∧
      banks x U y.1 t ∧ (y.2 = true ↔ Related K χ i j) ∧
      0 < b ∧ b + funds U k t ≤ each (Chain.cap x) + funds U k r := by
  by_cases a : need ((x,d),e i,e j) = true
  · have n : span (job x (e i) (e j)) = k false+1 := width p
    obtain ⟨z,t,b,l,g,q,m⟩ := (ready p a).run
      (d:=d.2) (r:=r false) (h false) ((p.valid false).height.trans_le (p.valid false).depth)
    let y := receive ((x,d),e i,e j) z
    have w := Engine.time_pos (Chain.cap x) (by omega : 0 < 1+b)
    let u := fun c : Bool => if c then r true else t
    refine ⟨y,u,1+b,?_,?_,?_,by omega,?_⟩
    · unfold Check Engine.Fork
      rw [ite_eq_left a]
      exact ⟨w,w,z,_,l,le_rfl,rfl⟩
    · intro c
      cases c
      · exact g
      exact h true
    · change decide (z.2.2.1 = 0) = true ↔ _
      rw [decide_eq_true_eq]
      exact emits p a q
    have L : z.2.2.1 ≤ 1 := q.cap
    have y := Nat.mul_le_mul_left (4*ticks (Chain.cap x)) L
    rw [Nat.mul_one] at y
    rw [n] at m
    change b+_ ≤ 1+_+4*ticks (Chain.cap x)*z.2.2.1 at m
    simp only [funds,u,each,ite_true,Bool.false_eq_true,ite_false]
    omega
  have w := Engine.time_pos (Chain.cap x) (by decide : 0 < 1)
  refine ⟨simple ((x,d),e i,e j),r,1,?_,h,bypass p d a,by decide,by unfold each; omega⟩
  unfold Check Engine.Fork
  rw [ite_eq_right a]
  exact ⟨w,w,rfl⟩

end NR15.Root.DNS.Spine
