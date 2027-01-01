import FastLDMI.Global.Vault.Held

/-! # A held certificate solves the current physical problem -/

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


def Valid (P : Input V K) (A : Node V K) (L : Matrix V V K) :=
  Real P (inside A.scope) A.hub A.rates L A.tree

def Answered (P : Input V K) (A : Node V K) (L : Matrix V V K) (X : Info V K) :=
  Solved P (inside A.scope) A.hub A.rates L X

theorem children (s : Surface P (inside C) x L)
    (z : ∀ i ∈ sons C x.m, Answered P (family C x.m x.q a i) L X) :
    Ready P (inside C) x L X := by
  intro i p
  rw [← part_def]
  exact z _ (source s p)

theorem Held.solved (z : Held c₀ R₀ F₀ A X) (r : Valid P A L)
    (t : Alt P.mat) (o : Honest P) : Answered P A L X := by
  induction z generalizing L with
  | point s =>
    dsimp only [Valid] at r
    cases r with | point p => exact point_solved s.seed t o p
  | pair s =>
    dsimp only [Valid] at r
    cases r with | pair p => exact pair_solved s.seed t o p
  | fork u _ ih =>
    dsimp only [Valid] at r
    cases r with
    | fork w k =>
      have e := children w.low (fun i y => ih _ y (child_real k y))
      exact u.localize.solved (u.machine.answer w e t o).1 w.center

theorem Held.fits (z : Held c₀ R₀ F₀ A X) (e : depth A ≤ H) :
    ∃ b, board R₀ A = some b ∧ Fits c₀.γ H A.scope A.hub X b.cell := by
  cases z with
  | point s | pair s =>
    obtain ⟨b,p,t⟩ := s.use
    exact ⟨_,p,t.mono (Nat.zero_le _)⟩
  | fork v _ => exact ⟨_,v.register,v.localize.fitted (v.machine.ready.mono e)⟩

theorem Shelf.change (z : Shelf c₀ R₀ F₀ C h q F X)
    (f : Same C X Y) (e : ∀ i ∈ C, r i = q i)
    (k : ∀ i ∈ C, ∀ j ∈ C, F' i j = F i j) :
    Shelf c₀ R₀ F₀ C h r F' Y := by
  obtain ⟨b,p,t⟩ := z.use
  exact ⟨adapted z.seed f e k,⟨_,p,f.fitted t⟩,z.bare⟩

theorem Held.localize (z : Held c₀ R₀ F₀ A X) (f : Same A.scope X Y) :
    Held c₀ R₀ F₀ A Y := by
  cases z with
  | point s => exact .point (s.change f (fun _ _ => rfl) (fun _ _ _ _ => rfl))
  | pair s => exact .pair (s.change f (fun _ _ => rfl) (fun _ _ _ _ => rfl))
  | fork v k => exact .fork {v with localize := v.localize.trans f} k

end
end FastLDMI.Global.Vault
