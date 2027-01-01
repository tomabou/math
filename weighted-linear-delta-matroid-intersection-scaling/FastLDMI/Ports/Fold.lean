import FastLDMI.Ports.Probe
import FastLDMI.Star.Testing
import LDMI.Reindex

/-!
# Principal minors with repeated indices

The index map can be noninjective on the whole space. Regularity at a
selection forces local injectivity, even over fields of characteristic two.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
variable {V U K : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U] [Field K]
  {s : Finset V} {A : Mat V K} {B : Mat U K} {j : V → U}

theorem no_repeat (r : Reg A s) {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (h : ∀ i ∈ s, A i x = A i y) : x = y := by
  by_contra n
  let z := Star.unitVec K x - Star.unitVec K y
  have g : Null A s z := by
    constructor
    · intro i d
      have a : x ≠ i := fun e => d (e ▸ hx)
      have b : y ≠ i := fun e => d (e ▸ hy)
      simp [z,Ne.symm a,Ne.symm b]
    · intro i hi
      change A i ⬝ᵥ z = 0
      rw [show z = Star.unitVec K x - Star.unitVec K y from rfl,dotProduct_sub,
        Star.dot_unit,Star.dot_unit,h i hi,sub_self]
  have w := r z g x
  simp [z,n] at w

theorem reg_fold (e : ∀ x ∈ s, ∀ y ∈ s, A x y = B (j x) (j y)) :
    Reg A s ↔ Set.InjOn j (s : Set V) ∧ Reg B (s.image j) := by
  have u : Reg A s → Set.InjOn j (s : Set V) := by
    intro r x hx y hy q
    apply no_repeat r hx hy
    intro i hi; rw [e i hi _ hx,e i hi _ hy,q]
  have g (z : Set.InjOn j (s : Set V)) : Reg A s ↔ Reg B (s.image j) := by
    let C : Mat s K := fun x y => A x.val y.val
    have i : Function.Injective (fun x : s => j x) :=
      fun x y w => Subtype.ext (z x.property y.property w)
    have a := reg_image (s := univ) (A := C) (B := A)
      (j := fun x : s => x.val) Subtype.val_injective (fun _ _ _ _ => rfl)
    have b := reg_image (s := univ) (A := C) (B := B)
      i (fun x _ y _ => e _ x.property _ y.property)
    have t : univ.image (fun x : s => x.val) = s := by ext; simp
    rw [t] at a
    rw [show univ.image (fun x : s => j x) = s.image j from by ext; simp] at b
    exact a.trans b.symm
  exact ⟨fun r => ⟨u r,(g (u r)).mp r⟩,fun k => (g k.1).mpr k.2⟩

namespace Port
variable {d : Finset V} {hub : V → V}
open Star

def spread (hub : V → V) (d : Finset V) := (d.disjSum d).image (pointer hub)
def Distinct (hub : V → V) (d : Finset V) := Set.InjOn (pointer hub) (↑(d.disjSum d))

omit [Fintype V] in
theorem spread_mem {i : V} :
    i ∈ spread hub d ↔ (∃ j ∈ d, hub j = i) ∨ i ∈ d := by
  simp only [spread,mem_image]
  constructor
  · rintro ⟨j,m,n⟩
    rcases j with j|j
    · exact Or.inl ⟨j,inl_mem_disjSum.mp m,n⟩
    · change j = i at n; subst i; exact Or.inr (inr_mem_disjSum.mp m)
  · rintro (⟨j,m,n⟩ | m)
    · exact ⟨.inl j,inl_mem_disjSum.mpr m,n⟩
    · exact ⟨.inr i,inr_mem_disjSum.mpr m,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem distinct_iff :
    Distinct hub d ↔ Set.InjOn hub ↑d ∧ ∀ i ∈ d, hub i ∉ d := by
  constructor
  · intro h
    exact ⟨fun x y z w e => Sum.inl.inj (@h (.inl x) (inl_mem_disjSum.mpr y)
      (.inl z) (inl_mem_disjSum.mpr w) e),fun i m t =>
      Sum.inl_ne_inr (@h (.inl i) (inl_mem_disjSum.mpr m) (.inr _) (inr_mem_disjSum.mpr t) rfl)⟩
  · rintro ⟨h,k⟩ (i|i) mi (j|j) mj e
    · exact congrArg inl (h (inl_mem_disjSum.mp mi) (inl_mem_disjSum.mp mj) e)
    · change hub i = j at e
      exact (k i (inl_mem_disjSum.mp mi) (e.symm ▸ inr_mem_disjSum.mp mj)).elim
    · change i = hub j at e
      exact (k j (inl_mem_disjSum.mp mj) (e ▸ inr_mem_disjSum.mp mi)).elim
    · exact congrArg inr (show i = j from e)

omit [Fintype V] in
theorem Distinct.even (h : Distinct hub d) : (spread hub d).card % 2 = 0 := by
  rw [spread,card_image_of_injOn h,card_disjSum]
  omega

end Port
end FastLDMI.Polar
