import FastLDMI.Global.Spoke.Groups

/-! # The cached evaluator and its height bound -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Spoke
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K} {l : ℤ} {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ} {p : Engine U K}


def fee (γ H : ℕ) := 300*(γ+1)*(H+1)

def bundle (a : Axis U) (e : U → V) (k : U) (φ : U → K)
    (p : Engine U K) (l : List V) (o : V → Engine V K) :=
  combine a e k φ p (visit l o)

theorem sum_time (j : 0 < n) (γ H : ℕ) :
    24+n*95+60*(γ+1)*(n+1)+(3+(9+fee γ H)*n) ≤ fee γ (H+1)*n := by
  unfold fee
  nlinarith only [j,Nat.mul_le_mul_left γ j]

theorem bundle_ok {p₀ : U} {r : U → ℤ} (a : Axis U)
    (v : Branch P (Isle.inside C) h q M l₀ φ x L)
    (d : Badge.Ready P (Isle.inside C) x L X)
    (b : Fork (Isle.inside C) X Y e k p₀ x φ l₀ s u r)
    (z : Types l C x.m)
    (t : Press.Computes (60*(γ+1)*(a.len+1)) (X.jump x e k p₀ φ l₀ u r) p)
    (w : ∀ i ∈ sons C x.m, Writes (Isle.inside (part C x.m i)) X.transform
      (fee γ H * (part C x.m i).card) (o i)) :
    Writes (Isle.inside C) Y.transform (fee γ (H+1)*C.card) (bundle a e k (φ ∘ e) p l o) := by
  have y := combine_ok a k (φ ∘ e) b.span (inZone d.contained) (visit_group v.low z d w) t
  rw [writes b.span (inZone b.off),b.transform]
  intro g
  refine (y g).mono ?_
  rw [length a b.span]
  exact sum_time (card_pos.mpr ⟨h,v.center⟩) _ _

def instant (V K : Type) : Engine V K := ref

theorem instant_ok (a : Sprout (Isle.inside C) h q L X) (d : h ∈ C) (γ H : ℕ) :
    Writes (Isle.inside C) X.transform (fee γ H*C.card) (instant V K) := by
  intro y
  have p := inZone a.off
  refine ⟨⟨fun i r => ?_,fun _ _ => rfl⟩,Nat.mul_pos (by unfold fee; positivity) (card_pos.mpr ⟨_,d⟩)⟩
  have e : X.transform i = (1 : Matrix V V K) i := by
    funext j
    by_cases w : j ∈ C
    · exact a.one _ _ r w
    rw [p _ r _ w,Matrix.one_apply,if_neg (show i ≠ j from fun z => w (z ▸ r))]
  exact (congrFun (one_mulVec y) i).symm.trans (congrArg (· ⬝ᵥ y) e.symm)

end
end FastLDMI.Global.Spoke
