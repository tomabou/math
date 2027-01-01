import FastLDMI.Global.Manual.Locate

/-! # Uniqueness of a directory key in a valid forest -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Manual
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {B L M : Matrix V V K} {q r : V → ℤ} {x : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A : Node V K}
    {s : List V} {b : Entry V W K} {f : V → ℕ}


def Live (P : Input V K) (A : Node V K) :=
  ∃ L, Real P (inside A.scope) A.hub A.rates L A.tree

def Node.key (A : Node V K) := (A.hub,A.scope.card)

variable {A' B' : Node V K} {U₀ : Store V K}

theorem Live.center (t : Live P A) : A.hub ∈ A.scope := by
  cases A with
  | mk C h q t₀ =>
    obtain ⟨L,g⟩ := t
    cases g with
    | point p => exact (p.singleton h).mpr rfl
    | pair p => exact (p.two h).mpr (Or.inl rfl)
    | fork z => exact z.center

theorem Live.child (t : Live P ⟨C,h,q,.fork l φ x a⟩) (z : i ∈ sons C x.m) :
    Live P (family C x.m x.q a i) ∧ (part C x.m i).card < C.card := by
  obtain ⟨L,t⟩ := t
  change Real P _ _ _ _ (.fork l φ x a) at t
  cases t with
  | fork f g => exact ⟨⟨_,child_real g z⟩,decrease f _⟩

theorem Within.subset (z : Within A B') : A.scope ⊆ B'.scope := by
  induction z with
  | self => rfl
  | fork _ _ ih => exact ih.trans (smaller ..)

theorem Within.live (z : Within A B') (t : Live P B') : Live P A := by
  induction z with
  | self => exact t
  | fork g _ ih => exact ih (t.child g).1

theorem Within.large (z : Within A B') (t : Live P B') (h : B'.scope.card ≤ A.scope.card) :
    A = B' := by
  cases z with
  | self => rfl
  | fork g p => exact ((card_le_card p.subset).trans_lt (t.child g).2).not_ge h |>.elim

theorem Within.unique (z : Within A B') (t : Live P B') (w : Within A' B')
    (p : A.key = A'.key) : A = A' := by
  induction z with
  | self => exact (w.large t (congrArg Prod.snd p).le).symm
  | @fork C h q l φ x a i A g y ih =>
    cases w with
    | self => exact (Within.fork g y).large t (congrArg Prod.snd p).ge
    | @fork _ _ _ _ _ _ _ j _ g' y' =>
      have n : A.hub = A'.hub := congrArg Prod.fst p
      have v : i = j := by
        have i₁ := (mem_part.mp (y.subset (y.live (t.child g).1).center)).2
        have j₁ := (mem_part.mp (y'.subset (y'.live (t.child g').1).center)).2
        rw [n] at i₁
        exact i₁.symm.trans j₁
      subst j
      exact ih (t.child g).1 y' p

theorem Member.live (w : Forest P (inside C) U₀ L) (z : Member C U₀ A) :
    Live P A := by
  obtain ⟨i,g,y⟩ := z
  exact y.live ⟨_,child_real w.stored g⟩

theorem Member.unique (w : Forest P (inside C) U₀ L)
    (z : Member C U₀ A) (u : Member C U₀ A') (p : A.key = A'.key) : A = A' := by
  have g := (z.live w).center
  have f := (u.live w).center
  obtain ⟨i,e,t⟩ := z
  obtain ⟨j,b,y⟩ := u
  have m := (mem_part.mp (t.subset g)).2
  have n := (mem_part.mp (y.subset f)).2
  rw [show A.hub = A'.hub from congrArg Prod.fst p] at m
  obtain rfl := m.symm.trans n
  exact t.unique ⟨_,child_real w.stored e⟩ y p

end
end FastLDMI.Global.Manual
