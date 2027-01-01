import FastLDMI.Global.Windowed.Insert

/-! # Rows and keys outside the sibling subtrees -/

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

variable {phase : Bool} {solver : Solver K}


def top (C : Finset V) (T : Store V K) := family C T.m T.q T.nodes

def Around (d : Depot.Grid V W) (C : Finset V) (m : V → V) (s : List V)
    (R₀ R₁ : Register V W K) (F₀ F₁ : Matrix W V K) :=
  (∀ i n, (∀ j ∈ s, i ∉ part C m j ∨ (part C m j).card < n) → R₁ i n = R₀ i n) ∧
  (∀ w, (∀ j ∈ s, ¬area d (part C m j) w) → F₁ w = F₀ w)

theorem Around.nil (d : Depot.Grid V W) (C : Finset V) (m : V → V)
    (R₀ : Register V W K) (F₀ : Matrix W V K) :
    Around d C m [] R₀ R₀ F₀ F₀ := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Around.insert (v : Apart d (part C m i) R₀ R₁ F₀ F₁)
    (a : Around d C m s R₁ R₂ F₁ F₂) :
    Around d C m (i::s) R₀ R₂ F₀ F₂ := by
  simp only [Around,List.forall_mem_cons]
  exact ⟨fun _ _ p => (a.1 _ _ p.2).trans (v.1 _ _ p.1),
    fun _ p => (a.2 _ p.2).trans (v.2 _ p.1)⟩

theorem Around.finish (a : Around d C m s R₀ R₁ F₀ F₁)
    (v : Apart d (part C m i) R₁ R₂ F₁ F₂) :
    Around d C m (i::s) R₀ R₂ F₀ F₂ := by
  simp only [Around,List.forall_mem_cons]
  exact ⟨fun _ _ p => (v.1 _ _ p.1).trans (a.1 _ _ p.2),
    fun _ p => (v.2 _ p.1).trans (a.2 _ p.2)⟩

theorem distinct (p : i ≠ j) : Disjoint (part C m i) (part C m j) :=
  disjoint_left.mpr fun _ h g => p (((mem_part.mp h).2.symm.trans (mem_part.mp g).2))

theorem Around.fresh (a : Around d C m s R₀ R₁ F₀ F₁) (p : i ∉ s) :
    Untouched d (part C m i) R₀ R₁ F₀ F₁ := by
  have z (j) (u : j ∈ s) : Disjoint (part C m i) (part C m j) :=
    distinct (fun e => p (e.symm ▸ u))
  exact ⟨fun _ t _ _ => a.1 _ _ fun _ e => Or.inl (disjoint_left.mp (z _ e) t),
    fun _ t => a.2 _ fun _ e y => disjoint_left.mp (z _ e) t.1 y.1⟩

theorem Around.apart (a : Around d C m s R₀ R₁ F₀ F₁) :
    Apart d C R₀ R₁ F₀ F₁ :=
  ⟨fun _ _ p => a.1 _ _ fun j _ =>
      p.imp (fun t v => t (smaller _ _ _ v)) (fun t => (card_le_card (smaller ..)).trans_lt t),
    fun _ p => a.2 _ fun _ _ y => p (subarea (smaller ..) y)⟩

theorem Around.holes (a : Around d C m s R₀ R₁ F₀ F₁)
    (p : Types s C m) (w : Holes d C m [] F₀) : Holes d C m [] F₁ :=
  w.reframe fun _ _ _ _ n =>
    a.2 _ fun _ t => n _ (p.2 ▸ List.mem_toFinset.mpr t)

end
end FastLDMI.Global.Windowed
