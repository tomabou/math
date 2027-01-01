import FastLDMI.Global.Vault.Fixed

/-! # Certificates stored for the active part of a script -/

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


structure Settings (V W : Type) where
  v : Axis V
  d : Depot.Grid V W
  γ : ℕ
  bands : Finset ℕ

variable {c₀ : Settings V W}

def Empty (d : Depot.Grid V W) (C : Finset V) (F : Matrix W V K) :=
  ∀ w, area d C w → 0 < d.tier w → F w = 0

def Holes (d : Depot.Grid V W) (C : Finset V) (m : V → V) (l : List W)
    (F : Matrix W V K) :=
  ∀ w, area d C w → 0 < d.tier w → w ∉ l →
    (∀ i ∈ sons C m, ¬ area d (part C m i) w) → F w = 0

def board (R₀ : Register V W K) (A : Node V K) := R₀ A.hub A.scope.card

structure Shelf (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (C : Finset V) (h : V) (q : V → ℤ) (B : Matrix V V K) (X : Info V K) : Prop where
  seed : Sprout (inside C) h q B X
  use : ∃ y, R₀ h C.card = some ⟨y,none⟩ ∧ Fits c₀.γ 0 C h X y
  bare : Empty c₀.d C F₀

def fork (C : Finset V) (h : V) (q : V → ℤ) (l : ℤ) (φ : V → K) (x : Bed V K)
    (a : V → Twig V K) : Node V K := ⟨C,h,q,.fork l φ x a⟩

structure Closed (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K)
    (C : Finset V) (h : V) (q : V → ℤ) (l : ℤ) (φ : V → K) (x : Bed V K)
    (a : V → Twig V K) (X Y Z : Info V K) (gift : Gift V W K) (pool : List W) (j : V) :
    Prop where
  count : j = hub c₀.v C x.m h
  room : Reserved c₀.d C x.m j pool
  cover : Holes c₀.d C x.m pool F₀
  machine : Layer c₀.γ (depth (fork C h q l φ x a)) c₀.bands C h j c₀.d.real c₀.d.owner
    pool x φ l X Y gift
  register : R₀ h C.card = some (Slate.save gift)
  ledger : Saved C c₀.d.real pool X gift.up F₀
  localize : Same C Y Z

inductive Held (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K) :
    Node V K → Info V K → Prop
| point {C h q X} (s : Shelf c₀ R₀ F₀ C h q 1 X) :
    Held c₀ R₀ F₀ ⟨C,h,q,.point⟩ X
| pair {C h q F J X} (s : Shelf c₀ R₀ F₀ C h q F X) :
    Held c₀ R₀ F₀ ⟨C,h,q,.pair F J⟩ X
| fork {C h q l φ x a X Y Z gift pool j}
    (v : Closed c₀ R₀ F₀ C h q l φ x a X Y Z gift pool j)
    (kids : ∀ i ∈ sons C x.m, Held c₀ R₀ F₀ (family C x.m x.q a i) X) :
    Held c₀ R₀ F₀ ⟨C,h,q,.fork l φ x a⟩ Z

def Full (c₀ : Settings V W) (R₀ : Register V W K) (F₀ : Matrix W V K) (A : Node V K) :=
  ∃ X, Held c₀ R₀ F₀ A X ∧ Visible A.scope c₀.d.real F₀ X

end
end FastLDMI.Global.Vault
