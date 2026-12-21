import WLMI.Weights.DenseCall

/-! # The second, independently randomized call produces a supporting price -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Flag
open Function LV Model Model.Build
variable {K ι κ : Type} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] {n l t b c : ℕ}
  {P : Policy} {A : Rep K ι} {a : Choice ι} {z : Paint ι} {w : ι → ℝ}

structure Seal (A : Rep K ι) (w : ι → ℝ) (a : Choice ι) (z : Paint ι) : Prop where
  live : law A (pick a)
  price : diff z = w
  dom : ∀ i e, Arc (law A) a i e → z e ≤ z (pick a i)

theorem Seal.upper (h : Seal A w a z) :
    Upper (chart A (pick a)) (z ∘ pick a) z :=
  fun i e he => h.dom i e ((exchange h.live i e).mp he)

theorem maximum (w : ι → ℝ) (h : ∃ a, law A (pick a)) : ∃ a, Aim (law A) w a 0 := by
  classical
  let s := Finset.univ.filter (fun a => law A (pick a))
  have hs : s.Nonempty := h.imp fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  obtain ⟨a,ha,hb⟩ := Finset.exists_max_image s (gainR w) hs
  exact ⟨a,(Finset.mem_filter.mp ha).2,fun b h =>
    by simpa using hb b (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

abbrev SignedPrice (n : ℕ) := Colors n × Price n

end WLMI.Flag
