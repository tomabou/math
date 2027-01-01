import FastLDMI.Global.Cot.Point

/-! # Verification of the complete transition for two-slot leaves -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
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

variable {i₁ i₂ : W}

variable {phase : Bool} {s₀ : Duo K} {A₀ A₁ : Matrix W W K}

variable (pair₀ : Arbor.Pair P (inside C) h q L F J) (s₁ : Stock γ d)


include s₁

theorem vacancy (s : Duo K) (t : Vault.Empty d C F₀) :
    Vault.Empty d C (paint (d.real i) (d.real j) s F₀) := by
  intro w p h
  have e (b : V) : w ≠ d.real b := fun z => by rw [z,s₁.live] at h; omega
  rw [other (e _) (e _)]
  exact t w p h

include pair₀

theorem preserved (s : Duo K) (w : W) (p : ¬ area d C w) :
    paint (d.real h) (d.real (P.mate h)) s F₀ w = F₀ w := by
  apply other
  · exact fun z => p (z.symm ▸ (Depot.real s₁).mpr pair₀.hub)
  exact fun z => p (z.symm ▸ (Depot.real s₁).mpr pair₀.partner)

omit s₁

theorem pair_start (u : Stock c₀.γ c₀.d)
    (r : Basic c₀.d C F₀) :
    In c₀ R₀ F₀ ⟨C,h,q,.pair F J⟩ (addCell c₀.v R₀ h C.card q)
      (rise c₀.d P h F F₀) := by
  have y := rise_seed pair₀ u r
  have z := (Spoke.newborn_ok c₀.v y pair₀.hub
    (fun i j p t u w => (((pair₀.two _).mp p).resolve_left u).trans
      (((pair₀.two _).mp t).resolve_left w).symm) c₀.γ 0).1
  exact ⟨⟨_,.pair ⟨y,⟨_,Slate.same ..,z⟩,vacancy u _ r.1⟩,fun _ _ => rfl⟩,
    outward pair₀.hub (preserved pair₀ u _)⟩

theorem pair_stop (u : Stock c₀.γ c₀.d)
    (r : Full c₀ R₀ F₀ ⟨C,h,q,.pair F J⟩) :
    Out c₀ R₀ F₀ ⟨C,h,q,.pair F J⟩ R₀ (fall c₀.d P h F F₀) := by
  obtain ⟨_,y,v⟩ := r
  cases y with
  | pair a =>
    exact ⟨⟨vacancy u _ a.bare,fun _ t => fall_row pair₀ u a.seed v t⟩,
      fun _ _ _ => rfl,preserved pair₀ u _⟩

end
end FastLDMI.Global.Cot
