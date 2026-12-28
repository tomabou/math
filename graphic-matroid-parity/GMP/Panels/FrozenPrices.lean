import GMP.Panels.FrozenArmFull
import UMP.HIShellContracts

/-!
# Prices in the chart immediately before the hit
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}

abbrev raw (_h : FrozenChart G s t k a) := (config G.matrix s).frozen t k

abbrev prices (_h : FrozenChart G s t k a) := ((config G.matrix s).frozen t k).positivePart

abbrev date (_h : FrozenChart G s t k a) := ((config G.matrix s).view t).time

def roots (_h : FrozenChart G s t k a) := Blocks.active G.matrix s

include h

theorem clock : h.raw.Clock h.date := h.frame.date.clock

theorem feasible' : h.prices.Feasible t.A :=
  Chart.positivePart_feasible h.clock.nonnegative h.feasible

theorem laminar : h.prices.Laminar :=
  fun H m K g => h.clock.laminar H (mem_filter.mp m).1 K (mem_filter.mp g).1

theorem pos (hi : h.family.keep k i) : h.members i ∈ h.prices.cuts :=
  (h.frame.date.positive hi.1).mpr hi

theorem good : PhaseLink.Reduced.GoodLevels s h.roots t k := by
  let c := config G.matrix s
  intro z
  change 0 ≤ Model.Status.price k (c.status t z) ∧
    (c.real z = true → 0 < Model.Status.price k (c.status t z))
  by_cases l : t.labeled z = true
  · have eq : c.status t z = .old (c.height t z) := by simp [Config.status,l]
    rw [eq,Model.Status.price]
    refine ⟨by omega,fun real => ?_⟩
    have m := List.mem_filter.mpr ⟨h.ok.2.2.1.walks.last l,real⟩
    have pos := List.length_pos_of_mem m
    have mass : (List.filter c.real (t.path z)).length = 2*c.height t z :=
      (history_core _ h.ok).mass _ l
    omega
  by_cases p : t.known z = true
  · have le : c.height t (t.parent z) ≤ k := h.facts.age z ⟨p,Bool.eq_false_iff.mpr l⟩
    simp only [Config.status,l,p,Bool.false_eq_true,↓reduceIte,Model.Status.price]
    omega
  have input : z ∉ c.input → c.real z ≠ true := by
    rintro out real
    cases z with
    | inl i => exact out (mem_input i.1 i.2)
    | inr i => cases real
  simp only [Config.status,l,p,Bool.false_eq_true,↓reduceIte]
  split
  · simp only [Model.Status.price]; omega
  · next no => simp [Model.Status.price,input no]

theorem price_level (z : Node n m) : h.prices.level z = (h.level z : ℤ) := by
  rw [level,h.positions.level]
  change h.prices.level z = ((h.prices.level z).toNat : ℤ)
  exact (Int.toNat_of_nonneg (h.good z).1).symm

theorem slice {B : Support (Node n m)}
    (sub : ((config G.matrix s).view t).Slice k (config G.matrix s).roots.toFinset
      (originals (embed m n (2*m+n+1))) t.dummy B) :
    h.raw.Labels h.date B ∧ h.prices.Admissible B := by
  have labels := h.stamps.labels (h.stamps.reads setup_lines.toOriginals h.facts.age) sub
  exact ⟨labels,labels.admissible h.clock⟩

end GMP.Panels.FrozenChart
