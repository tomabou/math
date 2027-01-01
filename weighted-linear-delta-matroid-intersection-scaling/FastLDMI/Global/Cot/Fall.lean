import FastLDMI.Global.Cot.Rise

/-! # Exact return to bare physical axes -/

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


include pair₀

theorem fall_formula (p : Sprout (inside C) h q F X) (w : i ∈ C) (j : V) :
    F h i * X.physical h j + F (P.mate h) i * X.physical (P.mate h) j =
      (1 : Matrix V V K) i j := by
  by_cases z : j ∈ C
  · let e : ↥C → V := Subtype.val
    have s : Span (inside C) e := ⟨Subtype.val_injective,fun t => t.property,fun r u => ⟨⟨r,u⟩,rfl⟩⟩
    obtain ⟨k,a⟩ := s.fill _ pair₀.hub
    obtain ⟨b,r⟩ := s.fill _ pair₀.partner
    obtain ⟨u,rfl⟩ := s.fill i w
    obtain ⟨v,rfl⟩ := s.fill j z
    have f := Matrix.mul_eq_one_comm.mp (p.factor s)
    have g := congrFun (congrFun f u) v
    rw [mul_apply,← pair₀.all s a r,sum_pair (pair₀.separate a r)] at g
    simpa [Matrix.one_apply,s.inj.eq_iff,a,r] using g
  rw [(p.off _ pair₀.hub _ z).2.1,(p.off _ pair₀.partner _ z).2.1]
  simp [Matrix.one_apply,show i ≠ j from fun e => z (e ▸ w)]

include s₁ in
theorem fall_row (p : Sprout (inside C) h q F X) (v : Visible C d.real F₀ X)
    (w : i ∈ C) :
    fall d P h F F₀ (d.real i) = (1 : Matrix V V K) i := by
  funext j
  have t := fall_formula pair₀ p w j
  rcases (pair₀.two _).mp w with y|y
  · rw [y,fall,first,v _ pair₀.hub,v _ pair₀.partner]
    rw [y] at t
    exact t
  rw [y,fall,second (s₁.back.injective.ne pair₀.ne),v _ pair₀.hub,v _ pair₀.partner]
  rw [y] at t
  exact t

end
end FastLDMI.Global.Cot
