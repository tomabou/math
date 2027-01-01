import FastLDMI.Crane.Ready
import FastLDMI.Crag.Rank

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}


theorem nonempty (n : S.Success B f d x) : d ≠ ∅ := by
  obtain ⟨i,m,_⟩ := Crane.visible n
  intro a
  rcases i with i|i <;> simp [a] at m

theorem source_off (d : Finset U) : ¬ S.Success B f d f := by
  intro n
  have v := n 0 1 (-1) (fun _ _ => rfl) (by simp) (by simp)
    (by intro i _;simp)
  exact one_ne_zero v.2.1

include w
theorem signal (m : S.Allowed d) (n : d ≠ ∅) :
    ∃ u : (U → K) →ₗ[K] K, ∀ x, S.Success B f d x ↔ u x ≠ 0 := by
  have b : Broken (S.pair B) (d.disjSum d) :=
    ⟨⟨fun i => w.alt.diag _,fun i j => w.alt.skew _ _⟩,by rw [card_disjSum];omega,
      fun e => n (w.strict _ m e)⟩
  obtain ⟨z,g,_⟩ := signal_exists b (f ∘ Star.pointer S.hub)
  let u : (U → K) →ₗ[K] K := {
    toFun := fun x => (x ∘ Star.pointer S.hub) ⬝ᵥ z
    map_add' := fun x y => add_dotProduct (x ∘ Star.pointer S.hub) (y ∘ Star.pointer S.hub) _
    map_smul' := fun c x => smul_dotProduct c (x ∘ Star.pointer S.hub) _ }
  exact ⟨u,fun x => g _⟩

theorem successful_add (m : S.Allowed d) (b : ¬S.Success B f d x)
    (e : S.Success B f d y) : S.Success B f d (x+y) := by
  obtain ⟨u,v⟩ := signal (w:=w) m (nonempty e)
  rw [v,not_ne_iff] at b
  rwa [v,map_add,b,zero_add,← v]

theorem cancel (m : S.Allowed d) (e : S.Success B f d x) (v : S.Success B f d y) :
    ∃ c : K, ¬S.Success B f d (x+c • y) := by
  obtain ⟨u,t⟩ := signal (w:=w) m (nonempty e)
  refine ⟨-u x / u y,?_⟩
  rw [t,not_ne_iff,map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ ((t _).mp v),add_neg_cancel]

end
end FastLDMI.Ibis
