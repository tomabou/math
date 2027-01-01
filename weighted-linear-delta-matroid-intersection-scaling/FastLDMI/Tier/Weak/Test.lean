import FastLDMI.Tier.Weak.Match

/-! # WP3 as an inequality for all realizations of two tests -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}


def WP3 (P : Book V K) (L : Polar.Change V K) (p : V → ℤ) : Prop :=
  ∀ i j, i ≠ j → P.mate i = i → P.mate j = j →
    ∀ J, Admits P L {i,j} J → 0 ≤ charges P J + p i + p j

theorem WP3.move (h : WP3 P L p) (A : Matrix V V K) :
    WP3 P (Polar.basis A * L) p :=
  fun i j a b c J k => h i j a b c J (admits_of_basis k)

theorem of_tight (z : Sheet P All x.toBed L) (s : Singles P.toInput t)
    (e : ∃ d, Distinct x.m d ∧ Reg (tight x.q x.B) (spread x.m d ∪ t)) :
    Matches P (slide x.B * L) x.q t := by
  let S := assembly P x.toBed L t
  have w := z.safe s
  have f := Table.at_root (z.full s)
    ((slide_iso (tight_alt w.alt (flipPrice S.q t))).mul (turn_iso K t))
  simp only [close_coord,Sheet.hub] at f
  have u : flipPrice S.q t = x.q := flip_twice ..
  have b : (∃ d, Distinct x.m d ∧ Reg (tight (flipPrice S.q t) x.B) (spread x.m d ∆ t)) := by
    rw [u]
    obtain ⟨d,r,k⟩ := e
    refine ⟨d,r,?_⟩
    have a := (alone z s).disjoint r
    rw [image_id] at a
    rw [symmDiff_eq_union a]
    exact k
  obtain ⟨U,⟨J,j,g⟩,o⟩ := f.mpr b
  have y := (w.exact j).mpr ⟨U,g,o⟩
  obtain ⟨a,h⟩ := charge z t J
  exact ⟨J,(admits z s J).mpr ⟨j,y.1⟩,a.symm.trans (y.2.trans h)⟩

theorem of_pivot (z : Sheet P All x.toBed L) (s : Singles P.toInput t)
    (p : Pivotable x.m (tight x.q x.B) t i) :
    i ∈ t ∧ ∃ j ∈ t, i ≠ j ∧ Matches P (slide x.B * L) x.q {i,j} := by
  obtain ⟨a,j,b,c,d⟩ := p
  refine ⟨a,j,b,c,of_tight z ?_ d⟩
  intro k z
  exact s _ ((show ({i,j} : Finset V) ⊆ t by grind) z)

theorem WP3.slack (h : WP3 P L p) (u : i ≠ j)
    (a : P.mate i = i) (b : P.mate j = j) (w : Matches P L q {i,j}) :
    q i + q j ≤ p i + p j := by
  obtain ⟨J,k,d⟩ := w
  have e := h i j u a b J k
  rw [cost,sum_insert (by simpa using u),sum_singleton] at d
  omega

end
end FastLDMI.Tier.Weak
