import FastLDMI.Global.Vault.Holes

/-! # Rows in an active region have support inside that region -/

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


theorem Held.archive (v : Held c₀ R₀ F₀ A X) (s : Valid P A L)
    (t : Alt P.mat) (o : Honest P)
    (u : area c₀.d A.scope r₀) (n : 0 < c₀.d.tier r₀)
    (m : i ∉ A.scope) : F₀ r₀ i = 0 := by
  induction v generalizing L with
  | point w | pair w => exact congrFun (w.bare _ u n) _
  | @fork C h q l φ x a X Y Z gift pool j f children₀ ih =>
    dsimp only [Valid] at s
    cases s with
    | fork b y =>
      by_cases g : r₀ ∈ pool
      · have rd := children b.low (fun _ p => (children₀ _ p).solved (child_real y p) t o)
        rcases f.machine.copies F₀ f.ledger _ g with z|⟨k,w,z⟩
        · exact congrFun z _
        rw [z]
        exact (rd.contained _ w _ m).2.1
      by_cases z : ∃ j ∈ sons C x.m, area c₀.d (part C x.m j) r₀
      · obtain ⟨j,p,d⟩ := z
        exact ih _ p (child_real y p) d (fun w => m (smaller _ _ _ w))
      push Not at z
      exact congrFun (f.cover _ u n g z) _

theorem Full.support (v : Full c₀ R₀ F₀ A) (s : Valid P A L)
    (t : Alt P.mat) (o : Honest P) (p : Stock c₀.γ c₀.d)
    (u : area c₀.d A.scope r₀) (m : i ∉ A.scope) : F₀ r₀ i = 0 := by
  obtain ⟨X,h,z⟩ := v
  by_cases n : 0 < c₀.d.tier r₀
  · exact h.archive s t o u n m
  rw [p.zero _ (Nat.eq_zero_of_not_pos n),z _ u.1]
  exact ((h.solved s t o).supported _ u.1 _ m).2.1

end
end FastLDMI.Global.Vault
