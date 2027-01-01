import FastLDMI.Tier.Trail.Medal

/-! # Recursive certificates for the changed ordinary edges -/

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



def Hit (D : Finset V) (c : V → Prop) := ∃ i, c i ∧ i ∈ D

def Tag (r : ℕ) (D : Finset V) (m : V → V) (w : V → ℤ) (c : V → Prop)
    (h : V) (q : V → ℤ) (j : Twig V K) : Prop :=
  match j with
  | .point | .pair .. => True
  | .fork l f b t => Hit D c →
    (Inventory.size c < r → Medal D m w c h q (.fork l f b t)) ∧
    (∀ i, c i → Tag r D m w (region c b.m (b.m i)) (b.m i) b.q (t (b.m i)))

variable {w' : V → ℤ} {b : ℕ}

theorem Medal.adjust (a : Medal D m w c h q j₀)
    (d : ∀ i, c i → (i ∈ D ↔ i ∈ J))
    (k : ∀ i, c i → q i = p i) (t : ∀ i, c i → w i = w' i) : Medal J m w' c h p j₀ := by
  obtain ⟨W,X,Y,ρ,s,g⟩ := a
  refine ⟨W,X,Y,ρ,s,?_⟩
  intro E Z N z y r
  have u : Stored E Z c h q N j₀ :=
    z.congr rfl ⟨fun _ u => k _ u,fun _ _ _ _ => rfl⟩
  have x := g E Z N u y ⟨r.1,fun _ i => (t _ i).trans (r.2 _ i)⟩
  rw [same_pull s d,show E.tile ρ q N = E.tile ρ p N by
    simp only [Book.tile,show q ∘ ρ = p ∘ ρ from funext fun i => k _ (s.mem i)]] at x
  exact x

theorem Tag.adjust (a : Tag b D m w c h q j₀)
    (d : ∀ i, c i → (i ∈ D ↔ i ∈ J))
    (k : ∀ i, c i → q i = p i) (t : ∀ i, c i → w i = w' i) : Tag b J m w' c h p j₀ := by
  induction j₀ generalizing c h q p with
  | point | pair => trivial
  | fork l f x y ih =>
    rw [Tag] at a ⊢
    rintro ⟨i,u,v⟩
    obtain ⟨e,n⟩ := a ⟨i,u,(d _ u).mpr v⟩
    refine ⟨fun z => (e z).adjust d k t,fun j r => ?_⟩
    exact ih _ (n _ r) (fun _ j => d _ j.1) (fun _ _ => rfl) (fun _ j => t _ j.1)

theorem Tag.miss (a : ¬Hit D c) : Tag b D m w c h q j₀ := by
  cases j₀ with
  | point | pair => trivial
  | fork => exact fun z => (a z).elim

end
end FastLDMI.Tier.Trail
