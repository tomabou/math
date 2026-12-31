import Rank2.Large.DenseFamily
import Mathlib.Logic.Equiv.Fin.Basic

/-! Two short address arrays suffice for the designated columns.
They depend only on the input size. For either array, fixing the key
leaves at most L possible labels. Jointly the two keys determine one
address in the original list. -/
set_option autoImplicit false
namespace Rank2.Large
open Finset

structure Keys (X U : Type) (l : ℕ) where
  key : Bool → X → U
  spare : Bool → X → Fin l
  both : ∀ {x y}, key false x = key false y → key true x = key true y → x = y
  short : ∀ b, Function.Injective (fun x => (key b x,spare b x))

namespace Keys
variable {X U C : Type} {l : ℕ}

def ofTriple {A : Type} (f : X ↪ A × Fin l × Fin l) : Keys X (A × Fin l) l := by
  let k := fun (b : Bool) (x : X) => ((f x).1, if b then (f x).2.2 else (f x).2.1)
  let t := fun (b : Bool) (x : X) => if b then (f x).2.1 else (f x).2.2
  refine ⟨k,t,?_,?_⟩
  · intro x y ha hb
    simp only [k,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at ha hb
    exact f.injective (Prod.ext ha.1 (Prod.ext ha.2 hb.2))
  · intro b x y he
    apply f.injective
    cases b <;> simp only [k,t,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq] at he
    · exact Prod.ext he.1.1 (Prod.ext he.1.2 he.2)
    · exact Prod.ext he.1.1 (Prod.ext he.2 he.1.2)

abbrev Short (r : ℕ) := Fin (r^2560) × Fin (r^320)

theorem size (r : ℕ) : Fintype.card (Short r) = r^2880 := by
  simp only [Short,Fintype.card_prod,Fintype.card_fin,← pow_add]

set_option exponentiation.threshold 4096 in
def make {m r : ℕ} (h : m ≤ r^3200) : Keys (Fin m) (Short r) (r^320) :=
  let e : Fin (r^2560) × Fin (r^320) × Fin (r^320) ≃
      Fin (r^2560*(r^320*r^320)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let f : Fin m ↪ Fin (r^2560*(r^320*r^320)) :=
    ⟨fun i => ⟨i.val, i.isLt.trans_le (by rw [← pow_add,← pow_add];exact h)⟩,
      fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (r^2560*(r^320*r^320)) → ℕ) h)⟩
  ofTriple (f.trans e.symm.toEmbedding)

noncomputable section

variable [Fintype X] [Fintype C] [DecidableEq U] [DecidableEq X]

def suspects (k : Keys X U l) (J : C × Bool → Finset U) :=
  univ.biUnion (fun s : C × Bool => univ.filter (fun x => k.key s.2 x ∈ J s))

theorem suspect_iff (k : Keys X U l) (J : C × Bool → Finset U) (x : X) :
    x ∈ k.suspects J ↔ ∃ s, k.key s.2 x ∈ J s := by simp [suspects]

omit [DecidableEq X] in
theorem bound (k : Keys X U l) (b : Bool) (J : Finset U) :
    (univ.filter fun x => k.key b x ∈ J).card ≤ J.card*l := by
  conv_rhs => rw [← Fintype.card_fin l,← card_univ,← card_product]
  apply card_le_card_of_injOn _ _ (k.short b).injOn
  intro x hx
  exact mem_product.mpr ⟨(mem_filter.mp hx).2,mem_univ _⟩

theorem suspects_size (k : Keys X U l) {J : C × Bool → Finset U}
    {s : ℕ} (h : ∀ i, (J i).card ≤ s) :
    (k.suspects J).card ≤ Fintype.card C*2*(s*l) := by
  rw [← Fintype.card_bool, ← Fintype.card_prod,← card_univ]
  exact card_biUnion_le_card_mul _ _ _ fun i _ =>
    (k.bound i.2 _).trans (Nat.mul_le_mul_right _ (h i))

theorem suspects_mono (k : Keys X U l) {J J' : C × Bool → Finset U}
    (h : ∀ i, J i ⊆ J' i) : k.suspects J ⊆ k.suspects J' := by
  intro x hx
  obtain ⟨i,hi⟩ := (k.suspect_iff J x).mp hx
  exact (k.suspect_iff J' x).mpr ⟨i,h i hi⟩

end
end Keys
end Rank2.Large
