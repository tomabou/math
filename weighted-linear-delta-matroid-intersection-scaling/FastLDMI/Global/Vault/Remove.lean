import FastLDMI.Global.Vault.Support

/-! # Exposing the child records by the archived inverse stage -/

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


def Out (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (A : Node V K) (R₁ : Register V W K) (F₁ : Matrix W V K) :=
  Loose c₀ R₁ F₁ A ∧ Apart c₀.d A.scope R₀ R₁ F₀ F₁

theorem remove (u : Stock c₀.γ c₀.d)
    (s : Live P (fork C h q l φ x a))
    (v : Full c₀ R₀ F₀ (fork C h q l φ x a)) :
    ∃ gift, R₀ h C.card = some (Slate.save gift) ∧
      Out c₀ R₀ F₀ (fork C h q l φ x a) R₀ (gift.down.image F₀) := by
  obtain ⟨Z,y,r⟩ := v
  unfold fork at y
  cases y with
  | @fork _ _ _ _ _ _ _ X Y _ gift pool j f kids =>
    have w := f.localize.symm.visible r
    obtain ⟨a',b,z⟩ := f.machine.pair.remove F₀ w f.ledger
    have k : ∀ i ∈ sons C x.m, Held c₀ R₀ (gift.down.image F₀) (family C x.m x.q a i) X :=
      fun _ t => (kids _ t).reframe (.refl _ _)
        (children_safe u f.room f.machine.best z t) (s.child t).1
    exact ⟨gift,f.register,⟨recovered u z f.cover b,expose_children k a'⟩,
      fun _ _ _ => rfl,fun _ p => off u f.room z p⟩

end
end FastLDMI.Global.Vault
