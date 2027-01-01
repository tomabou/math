import FastLDMI.Tier.Trail.History

/-! # Propagation of existing certificates down an opening trace -/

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



variable {b n : ℕ} {r₁ : Traverse.View V K}

theorem History.handle (g : History t D m w Y x)
    (v : Traverse.Opened policy x b n h l r₁) (i : V) :
    let y := Traverse.descend x h l r₁
    (Hit D (Rewrite.cell y i) → ∀ j, Rewrite.cell y i j → y.bank.owner j = Y.owner j) ∧
    Tag t D m w (Rewrite.cell y i) (y.m i) y.q (y.nodes (y.m i)) := by
  by_cases u : x.m i = h
  · by_cases r : Hit D (Rewrite.cell (Traverse.descend x h l r₁) i)
    · obtain ⟨j,a,d⟩ := r
      obtain ⟨u,v⟩ := g.area v u ⟨_,(v.finer a).trans u,d⟩
      exact ⟨fun _ => u,v⟩
    exact ⟨fun h => (r h).elim,Tag.miss r⟩
  have p : (Traverse.descend x h l r₁).nodes (x.m i) = x.nodes (x.m i) :=
    if_neg (show x.m (x.m i) ≠ h by rwa [v.valid.fixed])
  have off : ∀ j, x.part (x.m i) j → x.m j ≠ h := fun _ y q => u (y.symm.trans q)
  dsimp only
  rw [Rewrite.cell,v.outside u,old_m u,p]
  refine ⟨?_,(g.tags i).adjust (fun _ _ => Iff.rfl)
    (fun _ t => (if_neg (off _ t)).symm) (fun _ _ => rfl)⟩
  intro j a z
  rw [Traverse.descend,(retained x h _).owner (off _ z),g.same _ j a z]

theorem History.step (g : History t D m w Y y) (v : Route.Step policy x s y) :
    History t D m w Y x := by
  cases v with
  | openAt r =>
    refine ⟨?_,fun i => (g.handle r i).1,fun i => (g.handle r i).2⟩
    intro i a
    exact ((g.handle r i).1 ⟨i,rfl,a⟩ i rfl).trans
      ((g.same _ ⟨i,rfl,a⟩ i rfl).symm.trans (g.free _ a))

theorem History.back (g : History t D m w Y (z.stage a)) (d : n ≤ a) :
    History t D m w Y (z.stage n) := by
  induction d using Nat.decreasingInduction with
  | self => exact g
  | of_succ j e ih => exact ih.step (z.step ⟨j,e⟩)

end
end FastLDMI.Tier.Trail
