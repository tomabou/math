import GMP.Near.Geo.Store

/-!
# Choosing a third point from four tentative names

The two columns may have shared names. Remove a cancellation
first. If the support still has three members, at least one must
occur in the dictionary. The actual algorithm below uses at most
two dictionary probes for this decision.
-/

namespace GMP.Near.Third

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

variable {a b c d i j r : ℕ} {index : ℕ → ℕ} {allow : ℕ → Prop}


def hit (i x : ℕ) : Bit := if i = x then 1 else 0

def Covers (index : ℕ → ℕ) (a b c d : ℕ) :=
  ∃ i j r, (r = 0 ∨ index r ≠ 0) ∧
    ∀ x, x ≠ 0 → hit x a + hit x b + (hit x c + hit x d) ≠ 0 →
      x = i ∨ x = j ∨ x = r

theorem four (h : Covers index a b c d) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) : d = 0 := by
  by_contra hd
  obtain ⟨i,j,r,_,meet⟩ := h
  have x := meet a ha (by simp [hit,ab,ac,ad])
  have y := meet b hb (by simp [hit,ab.symm,bc,bd])
  have z := meet c hc (by simp [hit,ac.symm,bc.symm,cd])
  have w := meet d hd (by simp [hit,ad.symm,bd.symm,cd.symm])
  omega

theorem three (h : Covers index a b c 0) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (x : index a = 0) (y : index b = 0) :
    index c ≠ 0 := by
  intro z
  obtain ⟨i,j,r,book,meet⟩ := h
  have e : a ≠ r := by rintro rfl; exact book.elim ha (· x)
  have f : b ≠ r := by rintro rfl; exact book.elim hb (· y)
  have g : c ≠ r := by rintro rfl; exact book.elim hc (· z)
  have u := meet a ha (by simp [hit,ab,ac,ha])
  have v := meet b hb (by simp [hit,ab.symm,bc,hb])
  have w := meet c hc (by simp [hit,ac.symm,bc.symm,hc])
  omega

theorem congr (h : Covers index a b c d) {e f g k : ℕ}
    (law : ∀ F : ℕ → Bit,
      F a + F b + (F c + F d) = F e + F f + (F g + F k)) :
    Covers index e f g k := by
  obtain ⟨i,j,r,t,s⟩ := h
  exact ⟨i,j,r,t,fun u hu hs => s u hu (by rw [law]; exact hs)⟩

end GMP.Near.Third
