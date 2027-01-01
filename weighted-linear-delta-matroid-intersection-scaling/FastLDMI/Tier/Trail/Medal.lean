import FastLDMI.Tier.Trail.Unique

/-! # Witness attached to an ordinary edge which has changed membership -/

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



def Synced (m : V → V) (w : V → ℤ) (E : Book V K) (c : V → Prop) :=
  (∀ i, c i → m i = E.mate i) ∧ (∀ i, c i → w i = E.pay i)

def Medal (D : Finset V) (m : V → V) (w : V → ℤ) (c : V → Prop)
    (h : V) (q : V → ℤ) (t : Twig V K) :=
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (ρ : W → V), Arbor.Span c ρ ∧
    ∀ (E : Book V K) (Y : Bin V K) (N : Polar.Change V K), Stored E Y c h q N t →
      EmptyOn Y c → Synced m w E c → FullPrice (E.tile ρ q N) (pull ρ D)

theorem synced_tile (a : Stored E Y c h q N j₀) (b : Stored G Z c h p N₀ j₀)
    (u : EmptyOn Y c) (v : EmptyOn Z c) (s : Arbor.Span c ρ)
    (k : Synced m w E c) (r : Synced m w G c) (e : ∀ i, c i → q i = p i) :
    E.tile ρ q N = G.tile ρ p N₀ := by
  have pay : E.pay ∘ ρ = G.pay ∘ ρ := funext fun i =>
    (k.2 _ (s.mem i)).symm.trans (r.2 _ (s.mem i))
  have z : ∀ i, E.offset (ρ i) = G.offset (ρ i) := fun i =>
    (a.unspent u _ (s.mem i)).trans (b.unspent v _ (s.mem i)).symm
  have same : E.paired ρ = G.paired ρ := (paired_eq s (fun i t => (k.1 _ t).symm.trans (r.1 _ t)))
  have y : q ∘ ρ = p ∘ ρ := funext fun i => e _ (s.mem _)
  simp only [Book.tile,unique a b u v s,pay,z,same,y]

theorem medal (a : Stored E Y c h q N j₀) (u : EmptyOn Y c)
    (s : Arbor.Span c ρ) (k : Synced m w E c)
    (t : FullPrice (E.tile ρ q N) (pull ρ D)) :
    Medal D m w c h q j₀ := by
  refine ⟨W,inferInstance,inferInstance,ρ,s,?_⟩
  intro G Z M b v r
  rw [← synced_tile a b u v s k r (fun _ _ => rfl)]
  exact t

end
end FastLDMI.Tier.Trail
