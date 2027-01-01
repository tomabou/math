import FastLDMI.Global.Vault.Emit

/-! # Visible and free regions of a partially active forest -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Windowed
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ A₁ A₂ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {S₁ S₂ : Script V W K} {R₂ : Register V W K} {F₂ : Matrix W V K}


def Active (keep : Mask V) (A : Node V K) := keep A.hub A.scope.card = true

def base (d : Depot.Grid V W) (K : Type) [Field K] (w : W) : V → K :=
  if d.tier w = 0 then (1 : Matrix V V K) (d.owner w) else 0

structure Opened (c₀ : Settings V W) (keep : Mask V) (R₀ : Register V W K)
    (F₀ : Matrix W V K) (C : Finset V) (f : Node V K → Prop) : Prop where
  cover : ∀ A, f A → Active keep A →
    ∃ B, f B ∧ Active keep B ∧ A.scope ⊆ B.scope ∧ Full c₀ R₀ F₀ B
  free : ∀ w, area c₀.d C w →
    (∀ B, f B → Active keep B → ¬ area c₀.d B.scope w) → F₀ w = base c₀.d K w

def Partial (c₀ : Settings V W) (keep : Mask V) (R₀ : Register V W K)
    (F₀ : Matrix W V K) (A : Node V K) :=
  Opened c₀ keep R₀ F₀ A.scope (fun B => Within B A)

def Ready (c₀ : Settings V W) (keep : Mask V) (R₀ : Register V W K)
    (F₀ : Matrix W V K) (C : Finset V) (T : Store V K) :=
  Opened c₀ keep R₀ F₀ C (Member C T)

theorem Partial.of_full (z : Full c₀ R₀ F₀ A)
    (t : Active keep A) : Partial c₀ keep R₀ F₀ A :=
  ⟨fun _ g _ => ⟨_,.self _,t,g.subset,z⟩,fun _ p v => (v _ (.self _) t p).elim⟩

theorem Partial.full (w : Partial c₀ keep R₀ F₀ A) (s : Live P A)
    (p : Active keep A) : Full c₀ R₀ F₀ A := by
  obtain ⟨B,f,_,t,z⟩ := w.cover A (.self _) p
  exact f.large s (card_le_card t) ▸ z

theorem Partial.reframe (w : Partial c₀ keep R₀ F₀ A)
    (s : Stock c₀.γ c₀.d) (u : Live P A)
    (z : Untouched c₀.d A.scope R₀ R₁ F₀ F₁) : Partial c₀ keep R₁ F₁ A := by
  constructor
  · intro B t p
    obtain ⟨Y,f,e,k,w⟩ := w.cover _ t p
    exact ⟨Y,f,e,k,w.reframe (z.narrow f.subset) s (f.live u)⟩
  exact fun _ t q => (z.rows _ t).trans (w.free _ t q)

end
end FastLDMI.Global.Windowed
