import FastLDMI.Tier.Tail.Margin

/-! # The margin absorbs the price adjustment at the earlier boundary -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Tail
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service Panel
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable {a₀ : Axis T} {b₀ : Axis I} {pick : Picker T I K} {tax : Tariff}
  {l d₁ l₁ d₂ n c₁ c₂ k₀ : ℕ} {mode : Adapt.Mode} {y₀ : Snapshot T I K}

variable {A' R₀ : Mat (Axes T I) K} {β : I → ℤ}
  {γ h : ℕ} {r₀ : Record I}

variable {u₁ u₂ : Memory T I K} {cost paid : ℕ}

variable {cfg : Solver T I K} [DecidableEq K]



variable {π : Pricer T I K} {loc : Site T I K} {κ s R₁ : ℕ}
  {x₀ x₁ : Progress T I K}

theorem Ready.reprice (g : Ready cfg N₀ u' γ) (p : 300*unit cfg γ N₀ ≤ κ)
    {r k z U V j b : ℕ}
    (t : cost ≤ 64*(cfg.right.len+1)+z)
    (w : z+V ≤ U+κ*(cfg.threshold*Dispatch.root r+k)+64*(cfg.right.len+1)) (q : k ≤ j) :
    cost+V ≤ U+3*κ*(cfg.threshold*Dispatch.root r+(j+b)) := by
  have h : 128*(cfg.right.len+1) ≤ κ := by
    have := g.space
    have := g.small
    omega
  have m := Nat.mul_pos (show 0 < cfg.threshold by have := g.dimension.high; omega)
    (Dispatch.root_pos r)
  have a := Nat.le_mul_of_pos_right κ
    (show 0 < cfg.threshold*Dispatch.root r+(j+b) by omega)
  have c := Nat.mul_le_mul_left κ
    (show cfg.threshold*Dispatch.root r+k ≤ cfg.threshold*Dispatch.root r+(j+b) by omega)
  rw [Nat.mul_assoc 3]
  omega

theorem Increased.complete (g : Ready cfg N₀ u' γ) (p : Repairs cfg π γ N₀ κ R₁ loc)
    (a : Actual A α y f) (v : Numeric.Valid A' α B y)
    (b : loc.accepts f.tree) (r : Increased cfg γ N₀ A α y f s (R₁*s) x₀ x₁)
    (l : 0 < L) (d : 8*L ≤ s) (m : R₁*s ≤ cfg.threshold) (n : ℕ) :
    let z := finishAt cfg π α (x₁,s,n)
    Prepared cfg γ N₀ loc A α y L z.val ∧ z.val.snap.saved.saved = x₁.bits ∧
      Observation y.marks z.val.marks f.saved.saved x₀.bits z.val.snap.saved.saved ∧
      z.time+potential cfg γ N₀ z.val.snap ≤ potential cfg γ N₀ x₁.now.snap +
        3*κ*(cfg.threshold*Dispatch.root (R₁*s) +
          (flips f.saved.saved z.val.snap.saved.saved + changed y.marks z.val.marks)) := by
  have c := r.state.2
  obtain ⟨y',j,h,t⟩ := c.live a v
  have i := p.applied h c.funded (loc.keep c.location b) (r.review j) m c.clear
  rw [← t] at i
  obtain ⟨u,w⟩ := i
  obtain ⟨k,h₀,o⟩ := r.final j u l d
  dsimp only
  rw [finish_val]
  refine ⟨k,h₀,o,g.reprice p.enough (finish_time ..) w ?_⟩
  rw [u.same,r.state.1]

end
end FastLDMI.Tier.Tail
