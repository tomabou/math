import FastLDMI.Arms.TJ.Cull.Backward

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable {x y u v a d c z : K} {e f g : Bool}

variable [DecidableEq K] {p : Plane K}

namespace Trail
variable {s t : Trail I K} {r₀ r₁ : Flags K} {w : Style K}

theorem join (h : Sound U (beginAt w e U i p) s r₀)
    (g : Sound U (nextAt w e p r₀) t r₁)
    (h₁ : i ∉ s.reads) (h₂ : i ∉ t.reads) (d : Disjoint s.reads t.reads) :
    Sound U p (branch w e i s t) (done w e r₀ r₁) := by
  have size (ρ : I → K) (x y : K) :
      (stage s i w e ρ x y).checks.length = r₀.bits.length := h.size _ _ _
  refine ⟨?_,?_,fun a b c => both_out h g a b c,?_⟩
  · intro ρ x y
    simp only [run_branch,done,List.length_append,size,g.size]
  · intro n
    change (r₀.bits ++ r₁.bits)[n]? = some true ↔ _
    rcases lt_or_ge n r₀.bits.length with u|u
    · rw [List.getElem?_append_left u,h.detect]
      constructor
      · rintro ⟨ρ,x,y,q,v,l⟩
        obtain ⟨η,x,y,k,b,z⟩ := extend_left q v s h₁
        refine ⟨η,x,y,k,b,?_⟩
        simp only [run_branch]
        rw [first_left (by rw [size]; exact u),z]
        exact l
      rintro ⟨ρ,x,y,q,v,l⟩
      simp only [run_branch] at l
      rw [first_left (by rw [size]; exact u)] at l
      exact ⟨ρ,_,_,q,first_in q v,l⟩
    rw [List.getElem?_append_right u,g.detect]
    constructor
    · rintro ⟨τ,x,y,q,v,l⟩
      obtain ⟨b,ρ,k,f,j,r⟩ := extend_right h q v h₁ h₂ d
      refine ⟨ρ,_,_,k,b,?_⟩
      simp only [run_branch]
      rw [first_right (by rw [size];exact u),size,(w.send _ _).1,j,r]
      exact ⟨f,l⟩
    rintro ⟨ρ,x,y,q,v,l⟩
    simp only [run_branch] at l
    rw [first_right (by rw [size];exact u),size] at l
    exact ⟨ρ,_,_,q,(first_out h q v l.1).2,l.2⟩
  intro v u
  obtain ⟨b,τ,q,l,j⟩ := g.fill _ u
  obtain ⟨t₀,ρ,k,f,m,r⟩ := extend_right h q b h₁ h₂ d
  let D := flip e r₀.right r₀.left * r₁.right
  dsimp only [done]
  rw [←(w.scale r₁.left D v).1,←(w.scale r₁.left D v).2]
  unfold D
  rw [mul_assoc]
  refine ⟨t₀,ρ,k,?_⟩
  simp only [run_branch]
  rw [(w.send _ _).1,m,r,inactive_append]
  exact ⟨⟨f,l⟩,j⟩

theorem sound (u : t.Fresh) (U : Finset I) (p : Plane K) : Sound U p t (t.prune U p) := by
  induction t generalizing p with
  | last a => exact end_ok U p a
  | tap i t ih =>
    rw [prune]
    exact tap_ok (ih u.2 _) u.1
  | branch w e i s t ih jh =>
    obtain ⟨m,n,d,g,z⟩ := u
    rw [prune]
    exact join (ih g _) (jh z _) m n d

end Trail

end Cull

end
end FastLDMI.Arms.TJ
