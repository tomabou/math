import FastLDMI.Global.Vault.Transfer

/-! # Disjoint row updates and changes in the directory -/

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


def Keeps (C : Finset V) (R₀ R₁ : Register V W K) :=
  ∀ i ∈ C, ∀ n ≤ C.card, R₁ i n = R₀ i n

def Shield (d : Depot.Grid V W) (C : Finset V) (F₀ F₁ : Matrix W V K) :=
  ∀ w, area d C w → 0 < d.tier w → F₁ w = F₀ w

structure Untouched (d : Depot.Grid V W) (C : Finset V)
    (R₀ R₁ : Register V W K) (F₀ F₁ : Matrix W V K) : Prop where
  index : Keeps C R₀ R₁
  rows : ∀ w, area d C w → F₁ w = F₀ w

theorem Keeps.narrow (v : Keeps C R₀ R₁) (p : D ⊆ C) : Keeps D R₀ R₁ :=
  fun _ t _ b => v _ (p t) _ (b.trans (card_le_card p))

theorem Keeps.refl (C : Finset V) (R₀ : Register V W K) : Keeps C R₀ R₀ := fun _ _ _ _ => rfl

theorem Keeps.descend (p : D.card < C.card) (z : Option (Item V W K)) :
    Keeps D R₀ (Slate.change R₀ h C.card z) :=
  fun _ _ _ b => Slate.other _ _ (Or.inr (b.trans_lt p).ne)

theorem Shield.narrow (v : Shield d C F₀ F₁) (p : D ⊆ C) : Shield d D F₀ F₁ :=
  fun _ t => v _ (subarea p t)

theorem Untouched.narrow (v : Untouched d C R₀ R₁ F₀ F₁) (p : D ⊆ C) :
    Untouched d D R₀ R₁ F₀ F₁ :=
  ⟨v.index.narrow p,fun _ t => v.rows _ (subarea p t)⟩

theorem Shelf.reframe (v : Shelf c₀ R₀ F₀ C h q F X)
    (r : Keeps C R₀ R₁) (p : Shield c₀.d C F₀ F₁) (u : h ∈ C) :
    Shelf c₀ R₁ F₁ C h q F X := by
  refine ⟨v.seed,?_,fun i t f => (p i t f).trans (v.bare _ t f)⟩
  rw [r _ u _ le_rfl];exact v.use

theorem Closed.reframe (v : Closed c₀ R₀ F₀ C h q l φ x a X Y Z gift pool j)
    (r : Keeps C R₀ R₁) (p : Shield c₀.d C F₀ F₁) (u : h ∈ C) :
    Closed c₀ R₁ F₁ C h q l φ x a X Y Z gift pool j := by
  refine ⟨v.count,v.room,fun i t f b d => (p i t f).trans (v.cover _ t f b d),v.machine,
    (r _ u _ le_rfl).trans v.register,v.ledger.rename ?_,v.localize⟩
  intro i g
  have y := (v.room.2 i).mp g
  exact p i (aux_area y) (by rw [y.2.1]; exact Nat.succ_pos _)

theorem Held.reframe (v : Held c₀ R₀ F₀ A X)
    (r : Keeps A.scope R₀ R₁) (p : Shield c₀.d A.scope F₀ F₁) (u : Live P A) :
    Held c₀ R₁ F₁ A X := by
  induction v with
  | point s => exact .point (s.reframe r p u.center)
  | pair s => exact .pair (s.reframe r p u.center)
  | fork y _ ih =>
    exact .fork (y.reframe r p u.center)
      fun i t => ih i t (r.narrow (smaller ..)) (p.narrow (smaller ..)) (u.child t).1

theorem Full.reframe (v : Full c₀ R₀ F₀ A) (r : Untouched c₀.d A.scope R₀ R₁ F₀ F₁)
    (s : Stock c₀.γ c₀.d) (u : Live P A) : Full c₀ R₁ F₁ A := by
  obtain ⟨X,f,e⟩ := v
  exact ⟨_,f.reframe r.index (fun i t _ => r.rows _ t) u,
    fun i t => (r.rows _ ((Depot.real s).mpr t)).trans (e _ t)⟩

end
end FastLDMI.Global.Vault
