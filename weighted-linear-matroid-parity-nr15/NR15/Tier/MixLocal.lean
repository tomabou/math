import NR15.Tier.MixFrame
/-! The top dictionary conditions are local in the owner and
invariant under relabeling within a single star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs Classical
open NR15.Root.Tags NR15.Tier.Deal NR15.Digit
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ}
open NR15.Flag.Ordered NR15.Root
namespace Hybrid
open Submodule
variable {n p : ℕ} {J Y Z : Type} [DecidableEq Y] [DecidableEq Z]
  {owner : Fin p → J} {u : J} {r : Selection p → Channel F (Fin n)}
  {j : Fin n} {o : Y} {v : Y → Fin n → F} {L : Y → Selection p} {k : Y → ℕ}

def line (j : Fin n) (o : Y) (v : Y → Fin n → F) (y : Y) : Channel F (Fin n) :=
  if o = y then 1 else basisElt F j * gen F (v y)

def tailSpan (j : Fin n) (o : Y) (v : Y → Fin n → F) (k : Y → ℕ) (y : Y) :=
  span F (line j o v '' {z | k y < k z})

structure Local (owner : Fin p → J) (u : J) (r : Selection p → Channel F (Fin n))
    (j : Fin n) (o : Y) (v : Y → Fin n → F) (L : Y → Selection p) (k : Y → ℕ) : Prop where
  region : ∀ y i, i ∈ L y → owner i = u
  leading : ∀ y, ∃ t : F, t ≠ 0 ∧ r (L y) - t • line j o v y ∈ tailSpan j o v k y
  strict : ∀ y D, (∀ i ∈ D, owner i = u) → L y ⊂ D → r D ∈ tailSpan j o v k y
  first : ∀ y, o ≠ y → k o < k y
  real : ∀ y, L y = ∅ → y = o

theorem permuted (e : Z ≃ Y) (j : Fin n) (o : Y) (v : Y → Fin n → F) (z : Z) :
    line j (e.symm o) (v ∘ e) z = line j o v (e z) := by
  simp only [line,Equiv.symm_apply_eq,Function.comp_apply]

theorem same_span (e : Z ≃ Y) (j : Fin n) (o : Y) (v : Y → Fin n → F) (k : Y → ℕ) (z : Z) :
    tailSpan j (e.symm o) (v ∘ e) (k ∘ e) z = tailSpan j o v k (e z) := by
  unfold tailSpan
  congr 1
  ext x
  constructor
  · rintro ⟨i,m,rfl⟩
    exact ⟨e i,m,(permuted e j o v i).symm⟩
  rintro ⟨i,m,rfl⟩
  obtain ⟨i,rfl⟩ := e.surjective i
  exact ⟨i,m,permuted e j o v i⟩

theorem Local.reindex (a : Local owner u r j o v L k) (e : Z ≃ Y) :
    Local owner u r j (e.symm o) (v ∘ e) (L ∘ e) (k ∘ e) := by
  refine ⟨fun y => a.region (e y),?_,?_,?_,?_⟩
  · intro y
    simp only [permuted,same_span]
    exact a.leading _
  · intro y D h b
    rw [same_span]
    exact a.strict _ _ h b
  · intro y h
    rw [Function.comp_apply,e.apply_symm_apply]
    exact a.first _ (mt (Equiv.symm_apply_eq _).mpr h)
  exact fun y h => e.apply_eq_iff_eq_symm_apply.mp (a.real _ h)

variable {U H : Type} {D : Family F (Fin n) U} {R : Hubs D H}
  {f : Fin n → Prop} [DecidableEq H] [Fintype (Pillar R f)]
  {X : Pillar R f → Type} [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)]
  {owner₀ : Fin p → Pillar R f} {raw : Pillar R f → Selection p → Channel F (Fin n)}
  {a : ∀ i,X i} {w : ∀ i,X i → Fin n → F} {l : ∀ i,X i → Selection p} {q : ∀ i,X i → ℕ}

theorem per_star (c : Candidates owner₀ raw a w l q) (i : Pillar R f) :
    Local owner₀ i (raw i) (pivot i) (a i) (w i) (l i) (q i) :=
  ⟨c.dictionary.region i,c.dictionary.leading i,c.dictionary.strict i,c.first i,c.real i⟩

theorem combine (c : ∀ i, Local owner₀ i (raw i) (pivot i) (a i) (w i) (l i) (q i)) :
    Candidates owner₀ raw a w l q :=
  ⟨⟨fun i => (c i).region,fun i => (c i).leading,fun i => (c i).strict⟩,
    fun i => (c i).first,fun i => (c i).real⟩

end Hybrid
end NR15.Tier.Market

