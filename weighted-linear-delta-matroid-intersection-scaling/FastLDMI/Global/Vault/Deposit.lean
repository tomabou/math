import FastLDMI.Global.Vault.Remove

/-! # Register insertion and archiving of a positive stage -/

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


def In (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (A : Node V K) (R₁ : Register V W K) (F₁ : Matrix W V K) :=
  Full c₀ R₁ F₁ A ∧ Apart c₀.d A.scope R₀ R₁ F₀ F₁

theorem deposit (u : Stock c₀.γ c₀.d)
    (s : Live P (fork C h q l φ x a))
    (t : Prepared c₀.v c₀.γ c₀.d C h x φ l p)
    (z : Holes c₀.d C x.m [] F₀)
    (v : Visible C c₀.d.real F₀ X)
    (k : ∀ i ∈ sons C x.m, Held c₀ R₀ F₀ (family C x.m x.q a i) X)
    (b : Layer c₀.γ (depth (fork C h q l φ x a)) c₀.bands C h p.child c₀.d.real c₀.d.owner
      p.sheet.pool x φ l X Y gift) :
    In c₀ R₀ F₀ (fork C h q l φ x a)
      (Slate.change R₀ h C.card (some (Slate.save gift))) (gift.up.image F₀) := by
  obtain ⟨v₁,f,y⟩ := b.pair.place _ v (blank t.data.reserved b.best z)
  refine ⟨⟨Y,.fork (X:=X) (Y:=Y) (gift:=gift) (pool:=p.sheet.pool) (j:=p.child)
    ⟨t.heavy,t.data.reserved,secured u y z,b,Slate.same ..,f,.reflexive ..⟩ ?_,v₁⟩,
    outward s.center (fun _ e => off u t.data.reserved y e)⟩
  intro i g
  exact (k _ g).reframe (Keeps.descend (s.child g).2 _)
    (children_safe u t.data.reserved b.best y g) (s.child g).1

end
end FastLDMI.Global.Vault
