import FastLDMI.Window.Span.Calm

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Motion Star Scan
noncomputable section
namespace SpanRun
open Cruise
open Patch Foil Total Watch
open MM (Result)
open Polar.Bundle Polar.Port
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k : V} {F J t : Finset V} {m : V → V} {q : V → ℤ}
  {u θ c : ℤ} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {A B X : Matrix V V K} {M L : Polar.Change V K}
  {x y z : Store V K} {v : Axis V} {u₀ : Axis (H V)} {n b d : ℕ}
  {R T : V → Prop} {D δ : Decision V K} {order : List V} {κ : ℕ}
  {f g : V → K} {z₁ : Trace (H V)} {r : H V → ℕ} {s : State (H V) K}variable {a : V → Star.Kind} {l : ℤ} {H' : V → Prop}

variable (p : Route P Y t c θ x a f l y M) (e : Calm x a)
    (r₀ : Respects (-x.q) x.q x.B)
include p e r₀


theorem above (u₁ : 0 ≤ velocity x.m a i) (v₁ : velocity x.m a j = 1)
    (d₀ : x.q i + x.q j ≤ 0) : x.B i j = 0 := by
  by_cases h : x.q i + x.q j = 0
  · simpa [tight_apply,h] using e _ _ u₁ v₁
  by_contra n
  have := r₀ n
  rw [Pi.neg_apply] at this
  omega

omit p in
theorem quiet (h : x.q i + x.q j = 0)
    (d₀ : 0 ≤ velocity x.m a i) (v₁ : velocity x.m a j = 1) :
    x.B i j = 0 := by simpa [tight_apply,h] using e _ _ d₀ v₁

theorem steady (u₁ : velocity x.m a i = -1) (v₁ : velocity x.m a j = 1)
    (d₀ : x.q i + x.q j = 0) : y.B i j = x.B i j := by
  have w := p.chosen.saved l
  have y₀ : Cruise.through x.m x.q f l j = 0 := by
    by_contra n
    have := descends (w n).1 (w n).2
    omega
  rw [p.table,contact,Motion.Code.sparse,w.same_rate,y₀,zero_mul,zero_mul,sub_zero,sub_zero]
  by_cases n : Cruise.through x.m x.q f l i = 0
  · simp [n]
  have g : f i ≠ 0 := by intro h;exact n (by simp [Cruise.through,h])
  have z := p.chosen.later g
  have t := p.flow.ascends (w n).1
  have r : x.B (x.m i) j = 0 := above (i:=x.m i) (j:=j) p e r₀ (by omega) v₁ (by omega)
  simp [Carry.pending,r]

theorem stable : Stable x y a := by
  intro i j u₁ v₁
  rw [tight_apply,tight_apply,p.pricesEq]
  have h : prices x.m a x.q l i + prices x.m a x.q l j = x.q i + x.q j := by
    simp [prices,u₁,v₁];ring
  rw [h]
  split
  · exact steady p e r₀ u₁ v₁ (by assumption)
  rfl

theorem calm (u₁ : 0 ≤ l) : Calm y a := by
  intro i j r v₀
  rw [p.names] at r v₀
  rw [tight_apply,p.pricesEq]
  split
  · rename_i h
    have n (i : V) (t₁ : 0 ≤ velocity x.m a i) : Cruise.through x.m x.q f l i = 0 := by
      by_contra b₀
      obtain ⟨k,z⟩ := p.chosen.saved l b₀
      rw [descends k z] at t₁;omega
    have m : x.q i + x.q j ≤ 0 := by
      have := mul_nonneg u₁ r
      simp only [prices,v₀,mul_one] at h;omega
    rw [p.table,contact,Motion.Code.sparse,(p.chosen.saved l).same_rate,
      n i r,n j (by omega),above p e r₀ r v₀ m]
    simp
  rfl

end SpanRun

end
end FastLDMI.Gliding
