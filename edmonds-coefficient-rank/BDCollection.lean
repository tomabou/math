import BDStage
import OIRamsey

/-! # Finite Ramsey extraction of a universal collection of adequate templates -/
set_option autoImplicit false
noncomputable section
namespace BoundedRank
open Filter
open scoped Classical

variable {d m : ℕ} {F : Type} [Field F]

def collectColor (D : Data d m F) (n : ℕ) (f : Inc n m) (t : Test d) : Bool :=
  if e : t.arity = n then decide (t.Lit D (e.symm ▸ f)) else false

theorem color_at (D : Data d m F) (t : Test d) (f : Inc t.arity m) :
    collectColor D t.arity f t = true ↔ t.Lit D f := by
  simp [collectColor]

/-- For any fixed finite test budget, some uniform restriction of the
requested size is available, with a bound independent of the field. -/
theorem flat_extraction (s : Budget d) (K : ℕ) :
    ∃ L, ∀ {F : Type} [Field F] {m : ℕ}, L ≤ m →
      ∀ D : Data d m F, ∃ i : Inc K m, Flat s (pull D i) := by
  let a := s.2.sup Test.arity
  let colors := ↥s.2 → Bool
  let C := fun _ : ℕ => Fintype.card colors
  obtain ⟨L,hL⟩ := OI.finiteRamsey K C a
  refine ⟨L, ?_⟩
  intro F _ m hm D
  let encode := Fintype.equivFin colors
  let col : ∀ n, n ≤ a → Inc n m → Fin (C n) :=
    fun n _ f => encode (fun t => collectColor D n f t.val)
  obtain ⟨i,hi⟩ := hL m hm col
  refine ⟨i, ?_⟩
  intro t ht f g
  have b : t.arity ≤ a := Finset.le_sup (f := Test.arity) ht
  have eq := encode.injective (hi t.arity b f g)
  have same : collectColor D t.arity (f.trans i) t =
      collectColor D t.arity (g.trans i) t := congrFun eq ⟨t,ht⟩
  change t.Lit D (f.trans i) ↔ t.Lit D (g.trans i)
  rw [← color_at, ← color_at, same]

/-- Every large array has a bounded tuple with an adequate local pattern. -/
theorem collection (U : Profile d) (base : ℕ) :
    ∃ (s : Budget d) (L : ℕ), ∀ {F : Type} [Field F] [Infinite F] {m : ℕ},
      L ≤ m → ∀ D : Data d m F, ∃ (k h : ℕ) (i : Inc k m),
        0 < k ∧ k ≤ s.1 ∧ base ≤ h ∧ h ≤ s.1 ∧ Adequate U s h (pull D i) := by
  obtain ⟨s,hs⟩ := (stage U base []).exists
  obtain ⟨L,hL⟩ := flat_extraction s s.1
  refine ⟨s,L,?_⟩
  intro F _ _ m hm D
  obtain ⟨i,hi⟩ := hL hm D
  have empty : Meets [] (pull D i) := by
    intro r hr
    exact (List.not_mem_nil hr).elim
  obtain ⟨k,kpos,kb,j,h,hh,hb,ok⟩ := hs (pull D i) le_rfl hi empty
  exact ⟨k,h,j.trans i,kpos,kb,hh,hb,ok⟩

end BoundedRank
