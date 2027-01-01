import FastLDMI.Global.Vault.Assemble

/-! # Compatibility of the archived matrices with surviving marked phases -/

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


theorem Holes.change (f : Holes d C x.m pool F₀)
    (a : Quiet.Mirror (inside C) h h φ ψ x y) : Holes d C y.m pool F₀ := by
  unfold Holes
  simp only [Clay.parts a,Clay.groups a]
  exact f

theorem Closed.change (f : Closed c₀ R₀ F₀ C h q l φ x a X Y Z gift pool j)
    (u : h ∈ C) (k : Quiet.Mirror (inside C) h h φ ψ x y)
    (e : depth (fork C h r l ψ y a') = depth (fork C h q l φ x a)) :
    Closed c₀ R₀ F₀ C h r l ψ y a' X Y Z gift pool j :=
  ⟨f.count.trans (same_hub _ k u).symm,same_pool k f.room,f.cover.change k,
    by rw [e];exact f.machine.change k,f.register,f.ledger,f.localize⟩

theorem Held.transfer (z : Held c₀ R₀ F₀ A X) (f : Match D A B₁) (u : Live Q B₁) :
    Held c₀ R₀ F₀ B₁ X := by
  induction f generalizing X with
  | point s =>
    cases z with | point p => exact .point (p.change (.reflexive ..) s.rates (fun _ _ _ _ => rfl))
  | pair s t =>
    cases z with | pair p => exact .pair (p.change (.reflexive ..) s.rates t)
  | fork s t e ih =>
    cases z with
    | fork v y =>
      refine .fork (v.change u.center t (depth_match (.fork s t e) u)) ?_
      intro i p
      exact ih i p (y _ ((Clay.groups t) ▸ p)) (u.child p).1

theorem Full.transfer (z : Full c₀ R₀ F₀ A) (f : Match D A B₁) (u : Live Q B₁) :
    Full c₀ R₀ F₀ B₁ := by
  obtain ⟨X,s,g⟩ := z
  exact ⟨_,s.transfer f u,f.scope ▸ g⟩

end
end FastLDMI.Global.Vault
