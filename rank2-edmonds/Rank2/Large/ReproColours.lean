import Rank2.Large.Repro
import Rank2.Large.Catalog

/-! Fixed formulas for both the colouring and the quotient panels.
No oracle is selected for each possible subset or colour count. -/
set_option autoImplicit false
set_option exponentiation.threshold 2000
noncomputable section
namespace Rank2.Large
open Online
variable {q n C : ℕ} {I E : Type} [Fintype I] [Address I] [Fintype E] [Numbered E]
  [Address E] [DecidableEq I] [DecidableEq E]

namespace Paint

def engineAt (q n : ℕ) : Engine n I E (q^172) :=
  Ordinal.product Ordinal.short (q^403) (Slot n I) E (Fin (q^172))

def solverAt (q n : ℕ) : Solver I E n := fun S =>
  (colour (engineAt q n) S (q^56) (q^112) (error q)).ignoreOutput

theorem solverAt_ok (h : Dimensions q I E) (ht : Ordinal.Thin q) (hn : n ≤ 4*q^2) :
    Sound q (solverAt (I:=I) (E:=E) q n) := by
  have hq := h.big
  let m := engineAt (I:=I) (E:=E) q n
  have hm := ht 403 172 (by decide) (by decide) (Slot n I) E (Fin (q^172))
    (h.stack hn) h.labels_le (by simp)
  intro K _ _ g b A S ha
  have hb : Bounds m g A (q^403) b (q^808) (q^404) := ⟨hm,ha,h.rows_le,
    h.stack hn,h.labels_le,pow_pos (by omega) _,Nat.pow_le_pow_right (by omega) (by decide)⟩
  obtain ⟨T,J,B,hJ,hw⟩ := colour_spec hb (pow_pos (by omega) 56) (h.enough S)
  have hn' : n ≤ q^403 := (Mono.shift (a := 4) hn (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by decide))
  have hi : n * Fintype.card I ≤ q^403 := by simpa [Slot] using h.stack hn
  exact ⟨J,B,hJ,hw.ignoreOutput.weaken (colour_bound hq h.labels hn' hi le_rfl) le_rfl⟩

end Paint

namespace Assemble

def projectorAt (q : ℕ) (F : Finset E) : Projector I F :=
  ⟨Ordinal.inverse Ordinal.block (q^403) I F,
    Ordinal.product Ordinal.block (q^403) F E I,
    Ordinal.product Ordinal.block (q^403) I E F⟩

def catalogAt (q : ℕ) : Catalog I E :=
  ⟨Paint.solverAt q,projectorAt q⟩

theorem catalogAt_ok (hd : Paint.Dimensions q I E) (ht : Ordinal.Thin q)
    (hs : Ordinal.Square q) (he : Ordinal.Eliminate q C) :
    Valid q C (catalogAt (I:=I) (E:=E) q) := by
  refine ⟨hd,fun _ hn => Paint.solverAt_ok hd ht hn,?_⟩
  intro F
  have hi := hd.rows_le
  have hj := hd.labels_le
  have hf : Fintype.card F ≤ q^403 :=
    (Fintype.card_coe F).le.trans ((Finset.card_le_univ F).trans hj)
  exact ⟨he 403 907 (by decide) (by decide) I F hi hf,
    hs 403 907 (by decide) (by decide) F E I hf hj hi,
    hs 403 907 (by decide) (by decide) I E F hi hj hf⟩

end Assemble
end Rank2.Large
