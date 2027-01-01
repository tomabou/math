import FastLDMI.Global.Vault.Top

/-! # Splitting and recombining the leaf certificates -/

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


theorem adapted (a : Sprout (inside C) h q F X) (f : Same C X Y)
    (p : ∀ i ∈ C, r i = q i) (g : ∀ i ∈ C, ∀ j ∈ C, L i j = F i j) :
    Sprout (inside C) h r L Y := by
  refine ⟨f.contained a.off,fun i t => ?_,fun i t => ?_,fun i j t s => ?_,
    fun i j t s => ?_,fun i j t s => ?_,?_⟩
  · rw [← f.price i t,p i t];exact a.rate _ t
  · rw [← f.height i t];exact a.age _ t
  · rw [← f.output i t];exact a.payload _ _ t s
  · rw [← f.transform i t];exact a.one _ _ t s
  · rw [← f.grade i t];exact a.rows _ _ t s
  intro U _ _ e t
  rw [show Y.physical.submatrix e e = X.physical.submatrix e e from
    Matrix.ext fun i j => congrFun (f.physical _ (t.mem i)).symm _,
    show L.submatrix e e = F.submatrix e e from Matrix.ext fun i j => g _ (t.mem i) _ (t.mem j)]
  exact a.factor t

theorem point_solved (a : Sprout (inside C) h q 1 X)
    (t : Alt P.mat) (v : Honest P) (z : OrdinaryPoint P (inside C) h L) :
    Solved P (inside C) h q L X := by
  refine (adapted a (.reflexive ..) (fun _ _ => rfl) ?_).point t v z
  intro i p j s
  rw [(z.singleton i).mp p,(z.singleton j).mp s,z.read,Matrix.one_apply_eq]

theorem pair_solved (a : Sprout (inside C) h q F X)
    (t : Alt P.mat) (v : Honest P) (z : Arbor.Pair P (inside C) h q L F J) :
    Solved P (inside C) h q L X :=
  (adapted a (.reflexive ..) (fun _ _ => rfl) (fun i p j s => z.read i j p s)).pair t v z

theorem same_hub (v : Axis V) (a : Quiet.Mirror (inside C) h h φ ψ x y) (u : h ∈ C) :
    hub v C y.m h = hub v C x.m h := by
  have e : Slate.size C y.m = Slate.size C x.m := funext fun i => congrArg Finset.card (Clay.parts a i)
  simp only [hub,largest,bind_val,Pulse.read,a.parts h u,Clay.groups a,e]

theorem same_pool (a : Quiet.Mirror (inside C) h h φ ψ x y)
    (p : Reserved d C x.m j pool) : Reserved d C y.m j pool := by
  refine ⟨p.1,fun w => (p.2 w).trans ?_⟩
  exact and_congr_right fun u => by rw [a.parts _ u]

end
end FastLDMI.Global.Vault
