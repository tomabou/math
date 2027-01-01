import FastLDMI.DTree.Invoke

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

open MM Arms.Dag

variable {α : Fin k} {p : Processor K} {M N : ℕ} {U : ℝ} {exec : Inquiry V K}
    {φ : V → ℕ} {r : W → K}

/-! # One scheduled branch -/

def branch (p : Processor K) (exec : Inquiry V K) (φ : V → ℕ)
    (t : ℕ) (s : Traverse.Entry V K) (v : Index W) (ρ : W → V) (h : W) (r : W → K) :
    Result (Answer W K) :=
  let o := locate v ρ h s.origin
  let u := Registry.build v (s.item.low.m ∘ ρ) ρ φ t
  let b := Wire.prepare v s ρ o.value r
  let y := invoke p exec s v ρ o.value u.value b.value
  let a := Wire.respond v s ρ o.value y.value
  ⟨a.value,o.cost+u.cost+b.cost+y.cost+a.cost+steps [
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,
    .read,.read,.read,.read,.jump,.read,.read,.read,.read,.write]⟩

omit [Fintype W] [DecidableEq W] in
theorem found (v : Index W) (w : Slice (z.stage (α.val+1)) ρ h)
    (j : ρ h = (J α).item.hub) :
    Warp (J α) ρ (locate v ρ h (J α).origin).value h := by
  obtain ⟨o,b⟩ := w.exposed (z.step α) j
  exact ⟨b.span,locate_eq _ _ _ ⟨o,b.first⟩,j⟩

set_option maxHeartbeats 600000 in
theorem branch_ok (eng : Engine K p N M U) (n : Fintype.card W ≤ N)
    (a : Slice (z.stage (α.val+1)) ρ h) (d : ρ h = (J α).item.hub)
    (resp : Responds z σ α.isLt.le U M exec) (v : Index W)
    (q : Flags J φ) (g : r ≠ 0) :
    let x := branch p exec φ α.val (J α) v ρ h r
    Claim z σ α.isLt ρ h (r h ≠ 0) x.value ∧ r ⬝ᵥ x.value.ray ≠ 0 ∧
      ((x.cost+30:ℕ):ℝ) ≤ U * (reserve M J (α.val+1) ρ x.value:ℝ) := by
  let s := J α
  let o := locate v ρ h s.origin
  let u := Registry.build v (s.item.low.m ∘ ρ) ρ φ α.val
  let b := Wire.prepare v s ρ o.value r
  let y := invoke p exec s v ρ o.value u.value b.value
  let x := Wire.respond v s ρ o.value y.value
  have w : Warp s ρ o.value h := found v a d
  have t := (z.step α).good
  have l₀ := locate_work v ρ h s.origin
  rw [v.length] at l₀
  have l₁ := Registry.build_work v (s.item.low.m ∘ ρ) ρ h q α.isLt.le
  obtain ⟨f,x₀,x₁⟩ := registry_ok w v q z
  obtain ⟨b₁,l₂⟩ := Wire.prepare_ok v s ρ o.value h r w t
  obtain ⟨r₀,r₁,l₃⟩ := invoke_ok eng z n w resp v u.value f x₀ x₁ g b.value b₁
  obtain ⟨x₂,l₄⟩ := Wire.respond_ok v s ρ o.value h y.value w t
  have e : x.value = react s ρ o.value h y.value := x₂
  have j := enough (m:=y.cost) (c:=50+30) l₀ l₁ l₂ l₄ (by decide)
  change Claim z σ _ ρ h _ x.value ∧ r ⬝ᵥ x.value.ray ≠ 0 ∧
    ((o.cost+u.cost+b.cost+y.cost+x.cost+50+30:ℕ):ℝ) ≤ U * (reserve _ _ _ _ x.value:ℝ)
  rw [e,add_assoc _ 50 30]
  exact ⟨r₀,r₁,(Nat.cast_le.mpr j).trans l₃⟩

end
end FastLDMI.DTree
