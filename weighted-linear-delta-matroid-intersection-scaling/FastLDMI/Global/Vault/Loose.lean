import FastLDMI.Global.Vault.Change

/-! # State seen just before inserting a node -/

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


def Basic (d : Depot.Grid V W) (C : Finset V) (F₀ : Matrix W V K) :=
  Empty d C F₀ ∧ ∀ i ∈ C, F₀ (d.real i) = (1 : Matrix V V K) i

def Loose (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K) (A : Node V K) :=
  match A.tree with
  | .point | .pair .. => Basic c₀.d A.scope F₀
  | .fork _ _ x a =>
    Holes c₀.d A.scope x.m [] F₀ ∧
    ∀ i ∈ sons A.scope x.m, Full c₀ R₀ F₀ (family A.scope x.m x.q a i)

def Apart (d : Depot.Grid V W) (C : Finset V)
    (R₀ R₁ : Register V W K) (F₀ F₁ : Matrix W V K) : Prop :=
  (∀ i n, i ∉ C ∨ C.card < n → R₁ i n = R₀ i n) ∧
  (∀ w, ¬area d C w → F₁ w = F₀ w)

theorem Apart.unchanged (d : Depot.Grid V W) (C : Finset V) (R₀ : Register V W K)
    (F₀ : Matrix W V K) : Apart d C R₀ R₀ F₀ F₀ := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Apart.trans {R₂ : Register V W K} {F₂ : Matrix W V K}
    (v : Apart d C R₀ R₁ F₀ F₁) (u : Apart d C R₁ R₂ F₁ F₂) :
    Apart d C R₀ R₂ F₀ F₂ :=
  ⟨fun _ _ t => (u.1 _ _ t).trans (v.1 _ _ t),fun _ t => (u.2 _ t).trans (v.2 _ t)⟩

theorem Apart.widen (v : Apart d C R₀ R₁ F₀ F₁) (p : C ⊆ D) :
    Apart d D R₀ R₁ F₀ F₁ :=
  ⟨fun i n z => v.1 _ _ (z.imp (fun t u => t (p u)) (fun t => (card_le_card p).trans_lt t)),
    fun _ z => v.2 _ (fun e => z (subarea p e))⟩

theorem Apart.off (v : Apart d C R₀ R₁ F₀ F₁) (p : Disjoint C D) :
    Untouched d D R₀ R₁ F₀ F₁ :=
  ⟨fun i t _ _ => v.1 _ _ (Or.inl (fun e => disjoint_left.mp p e t)),
    fun i t => v.2 _ (fun e => disjoint_left.mp p e.1 t.1)⟩

theorem Apart.live (v : Apart c₀.d C R₀ R₁ F₀ F₁)
    (s : Stock c₀.γ c₀.d) (p : i ∉ C) :
    F₁ (c₀.d.real i) = F₀ (c₀.d.real i) := v.2 _ (mt (Depot.real s).mp p)

theorem Basic.reframe (v : Basic c₀.d C F₀) (s : Stock c₀.γ c₀.d)
    (a : ∀ w, area c₀.d C w → F₁ w = F₀ w) : Basic c₀.d C F₁ :=
  ⟨fun _ t g => (a _ t).trans (v.1 _ t g),fun _ t => (a _ ((Depot.real s).mpr t)).trans (v.2 _ t)⟩

theorem Holes.reframe (v : Holes d C m pool F₀)
    (a : ∀ w, area d C w → 0 < d.tier w → w ∉ pool →
      (∀ i ∈ sons C m, ¬ area d (part C m i) w) → F₁ w = F₀ w) :
    Holes d C m pool F₁ :=
  fun _ t b o x => (a _ t b o x).trans (v _ t b o x)

end
end FastLDMI.Global.Vault
