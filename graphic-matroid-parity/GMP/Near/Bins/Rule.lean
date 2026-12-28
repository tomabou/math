import GMP.Near.Bins.Cover

/-!
# The per-copy selection rule

Within an owner the numerical decision is constant when the
prescribed threshold comparisons agree. The program may take a
separate bounded decision cost per reference. Its inputs are the
copy number and a single representative record. In particular it
can read the four ranks even when the original row was deleted.
-/

namespace GMP.Near.Bins

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed

structure Rule (x : Epoch) where
  copies : ℕ
  accepts : ℕ → ℕ → Prop
  same : ∀ l, l < copies → ∀ i j, i < length x.1 → j < length x.1 → Agree x i j →
    (accepts l i ↔ accepts l j)

abbrev Task := ℕ × Row

structure Gate (E : Type) where
  call : E × Task → Run Bool
  check : Checked Bit (fun v => keep v (call v))

variable {E : Type} {x : Epoch}

def Rule.Chosen (R : Rule x) (l u i : ℕ) :=
  ∃ j < length x.1, owner (file x.1) j = u ∧ row (file x.1) j = i ∧ R.accepts l j

def Testing (R : Rule x) (S : Snapshot E) (g : Gate E) (C : ℕ) :=
  ∀ e, S.valid e → ∀ l, l < R.copies → ∀ i, i < length x.1 →
    let y := g.call (e,l,record (file x.1) i)
    (y.1 = true ↔ R.accepts l i) ∧ y.2 ≤ C

def Link (R : Rule x) (l b r : ℕ) :=
  r < totalBins x.1 ∧ ∀ i, Refers x r i ↔ Refers x b i ∧ R.accepts l i

variable {S : Snapshot E} {R : Rule x} {g : Gate E} {e : E} {C l b : ℕ}

theorem missing (ok : Correct x) (no : ¬ representative x.1 b < length x.1)
    (hb : b < totalBins x.1) : Link R l b 0 := by
  refine ⟨by unfold totalBins; omega,?_⟩
  intro i
  exact iff_of_false (Refers.zero ok.1) (fun m => no (m.1.agree ok hb).2.1)

theorem by_rep (ok : Correct x) (hl : l < R.copies) (hb : b < totalBins x.1)
    (v : Bool) (equiv : v = true ↔ R.accepts l (representative x.1 b)) :
    Link R l b (if v then b else 0) := by
  have fixed (i) (m : Refers x b i) : v = true ↔ R.accepts l i := by
    obtain ⟨lo,hi,agree⟩ := m.agree ok hb
    exact equiv.trans (R.same l hl i _ lo hi agree).symm
  split
  next yes => exact ⟨hb,fun i => ⟨fun m => ⟨m,(fixed i m).mp yes⟩,And.left⟩⟩
  next no =>
    exact ⟨by unfold totalBins; omega,
      fun i => iff_of_false (Refers.zero ok.1) (fun m => no ((fixed i m.1).mpr m.2))⟩

end GMP.Near.Bins
