import FastLDMI.Tier.Trail.Transport

/-! # Transport of certificates to arbitrary spanned submatrices -/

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



variable {U : Type} [Fintype U] [DecidableEq U] {κ : U → V}

theorem pull_comp (η : W ≃ U) (κ : U → V) (D : Finset V) :
    pull (κ ∘ η) D = pull η (pull κ D) := by
  ext i; simp

theorem cap (η : W ≃ U) (D : Finset U) :
    (E.tile (κ ∘ η) q N).cap (pull η D) = (E.tile κ q N).cap D := by
  unfold Polar.Table.cap Book.tile
  dsimp only
  rw [←Function.comp_assoc,cost_cast]
  have h := η.sum_comp (fun i => E.offset (κ i))
  have k := η.sum_comp (q ∘ κ)
  simp only [Function.comp_apply] at h k ⊢
  rw [h,k]

theorem literal (η : W ≃ U) (D : Finset U) (x : E.paired κ D) :
    E.paired (κ ∘ η) (pull η D) := by
  intro i j
  obtain ⟨k,t,b,y⟩ := x (η i) ((mem_pull ..).mp j)
  exact ⟨η.symm k,by simp [t],by simp [b],fun v => y (by rw [v,η.apply_symm_apply])⟩

theorem Medal.any (h₀ : Medal D m w c h q j₀)
    (a : Stored E Y c h q N j₀) (v : EmptyOn Y c) (z : Synced m w E c)
    (s : Arbor.Span c ρ) :
    FullPrice (E.tile ρ q N) (pull ρ D) := by
  obtain ⟨U,F,G,κ,t,y⟩ := h₀
  obtain ⟨η,u⟩ := s.equiv t
  rw [← show κ ∘ η = ρ from funext u,pull_comp]
  obtain ⟨i,d⟩ := t.fill _ a.face.center
  have k := a.face.good t i d
  have r : Arbor.Span c (κ ∘ η) := by rw [show κ ∘ η = ρ from funext u]; exact s
  obtain ⟨j,b⟩ := r.fill _ a.face.center
  have w := y E Y N a v z
  exact cast η k (a.face.good r j b).toSafe w (block_block ..).symm rfl (literal η _ w.1) (cap ..)

end
end FastLDMI.Tier.Trail
