import FastLDMI.Global.Vault.Answer

/-! # Every exposed family can directly drive the next emission -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Vault
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}


def defaultInfo (V K : Type) [Field K] : Info V K :=
  ⟨0,0,fun _ => ∅,0,0,0⟩

theorem assembled_all
    (u : ∀ i ∈ C, m i ∈ sons C m)
    (z : ∀ i ∈ sons C m, Full c₀ R₀ F₀ (family C m q a i)) :
    ∃ X, Visible C c₀.d.real F₀ X ∧
      ∀ i ∈ sons C m, Held c₀ R₀ F₀ (family C m q a i) X := by
  have k : ∀ i, ∃ X, i ∈ sons C m →
      Held c₀ R₀ F₀ (family C m q a i) X ∧ Visible (part C m i) c₀.d.real F₀ X := by
    intro i
    by_cases t : i ∈ sons C m
    · obtain ⟨X,y,p⟩ := z i t
      exact ⟨X,fun _ => ⟨y,p⟩⟩
    exact ⟨defaultInfo ..,fun e => (t e).elim⟩
  choose g n using k
  refine ⟨gather m g,?_,fun i t => (n _ t).1.localize (assembled ..)⟩
  intro i p
  exact (n _ (u _ p)).2 i (mem_part.mpr ⟨p,rfl⟩)

theorem presented
    (w : Forest P (inside C) T L)
    (t : Alt P.mat) (o : Honest P)
    (z : ∀ i ∈ sons C T.m, Full c₀ R₀ F₀ (family C T.m T.q T.nodes i))
    (e : ∀ i ∈ sons C T.m, depth (family C T.m T.q T.nodes i) ≤ H) :
    ∃ X, Visible C c₀.d.real F₀ X ∧
      (∀ i ∈ sons C T.m, Held c₀ R₀ F₀ (family C T.m T.q T.nodes i) X) ∧
      Badge.Ready P (inside C) T.toBed L X ∧ Reads c₀.γ H C T.m X R₀ := by
  obtain ⟨X,p,k⟩ := assembled_all (fun _ => source w.toSurface) z
  exact ⟨X,p,k,children w.toSurface (fun _ u => (k _ u).solved (child_real w.stored u) t o),
    fun _ u => (k _ u).fits (e _ u)⟩

theorem expose_children (z : ∀ i ∈ sons C x.m, Held c₀ R₀ F₀ (family C x.m x.q a i) X)
    (w : Visible C c₀.d.real F₀ X) :
    ∀ i ∈ sons C x.m, Full c₀ R₀ F₀ (family C x.m x.q a i) :=
  fun _ u => ⟨_,z _ u,fun _ p => w _ (smaller _ _ _ p)⟩

end
end FastLDMI.Global.Vault
