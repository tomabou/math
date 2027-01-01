import FastLDMI.Tier.Trail.Tag

/-! # Membership changes from earlier rounds remain at ordinary edges -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trail
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

open Rewrite Track



structure History (b : ℕ) (D : Finset V) (m : V → V) (w : V → ℤ)
    (Y : Bin V K) (x : Traverse.State V K) : Prop where
  free : ∀ i ∈ D, x.bank.owner i = none
  same : ∀ i, Hit D (Rewrite.cell x i) → ∀ j, Rewrite.cell x i j → x.bank.owner j = Y.owner j
  tags : ∀ i, Tag b D m w (Rewrite.cell x i) (x.m i) x.q (x.nodes (x.m i))

variable {b n : ℕ} {r₁ : Traverse.View V K}

theorem History.lower (g : History t D m w Y x)
    (v : Traverse.Opened policy x b n h l r₁) (u : x.m i = h)
    (d : Hit D (x.part h)) :
    (∀ j, x.m j = h → r₁.inner.owner j = x.bank.owner j) ∧
    Tag t D m w (region (x.part h) r₁.below.m (r₁.below.m i)) (r₁.below.m i)
      r₁.below.q (r₁.below.nodes (r₁.below.m i)) := by
  have z := g.tags i
  rw [Rewrite.cell,u] at z
  cases v.disk with
  | packet _ pin =>
    obtain ⟨j,s,d⟩ := d
    have f := g.free j d
    rw [pin _ s] at f
    contradiction
  | ordinary e _ =>
    rw [e,Tag] at z
    exact ⟨fun _ _ => rfl,(z d).2 _ u⟩

theorem History.area (g : History t D m w Y x)
    (v : Traverse.Opened policy x b n h l r₁) (u : x.m i = h)
    (d : Hit D (x.part h)) :
    let y := Traverse.descend x h l r₁
    (∀ j, Rewrite.cell y i j → y.bank.owner j = Y.owner j) ∧
    Tag t D m w (Rewrite.cell y i) (y.m i) y.q (y.nodes (y.m i)) := by
  obtain ⟨s,k⟩ := g.lower v u d
  have p : (Traverse.descend x h l r₁).nodes (r₁.below.m i) =
      r₁.below.nodes (r₁.below.m i) := if_pos (v.sub u)
  have y := g.same i
  rw [Rewrite.cell,u] at y
  dsimp only
  rw [Rewrite.cell,v.inside u,new_m u,p]
  refine ⟨?_,k.adjust (fun _ _ => Iff.rfl) (fun _ t => (if_pos t.1).symm) (fun _ _ => rfl)⟩
  intro j a
  rw [Traverse.descend,(restored x h _).owner a.1,s _ a.1,y d _ a.1]

end
end FastLDMI.Tier.Trail
