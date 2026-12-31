import NR53.ParentSeat
import NR53.ArrivalSort

/-! A single comparison code handles ordinary insertion and reuse.
Its operands come exclusively from the data before the update. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
open Finset UMP.HI UMP.HI.Config
variable {V F : Type} [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
  {s : UMP.HI.State V F} {c : Config V}
  {x y u v z : V} {p q : List V} {f : UMP.HI.Fork V} {k : ℕ}

variable {e : V → ℕ} {a : ArmIndex} {j : ℕ} {t : UMP.HI.State V F}

theorem old_key (g : Named e c s a) (ok : c.ChartSource s) (act : s.Available)
    (r : c.Route s x y f) (m : u ∈ entrances s f.arms) :
    homeSeat a (e u) = seat c s (s.parent u) ∧ s.Listed (s.parent u) := by
  obtain ⟨h,l⟩ := in_entrances.mp m
  have n := listed_parent ok act ⟨r.known _ (f.contains s h),l⟩
  exact ⟨by rw [homeSeat,g.pred _ (ok.2.2.1.tracked.names.waiting _ l),g.slots _ n],n⟩

theorem make_keys (bank : c.Bank) (scan : c.MergeScan s k x y)
    (found : s.fork x y = some f) (g : Named e c s a) (act : s.Available)
    (ord : SlotOrder s) (ent : entrances t f.arms = entrances s f.arms)
    (order : ∀ i ∈ f.arms, ∀ l ∈ f.arms, pr c t i ≤ pr c t l ↔ pr c s i ≤ pr c s l)
    (ret : ∀ i ∈ entrances s f.arms, drops j (e i) = t.retired i)
    (final : ∀ i, (c.merge s k x y).retired i = t.retired i) : SortedKeys e a j c t f := by
  have ok := scan.step.ready.good
  have r := (scan.found bank found).1
  have core := bank.beforeChart.core s ok
  constructor
  · intro u hu v hv
    rw [ent] at hu hv
    obtain ⟨eq,m⟩ := old_key g ok act r hu
    obtain ⟨er,n⟩ := old_key g ok act r hv
    rw [eq,er,earlier_iff ok ord ok.2.2.1.tracked.table.budget m n]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [← not_le,← not_le (a := pr c t v),order v (in_entrances.mp hv).1 u (in_entrances.mp hu).1]
    rfl
  · rw [ent];exact ret
  · intro u hu v hv ne eq
    rw [ent] at hu hv
    have i := in_entrances.mp hu
    have l := in_entrances.mp hv
    have parents : s.parent u = s.parent v :=
      core.ord.unique _ _ (ok.1.1.places.parent _ (r.known _ (f.contains s i.1)))
        (ok.1.1.places.parent _ (r.known _ (f.contains s l.1)))
        (le_antisymm ((order _ i.1 _ l.1).mp eq.le) ((order _ l.1 _ i.1).mp eq.ge))
    have d := scan.tie_retired bank found i l parents ne
    rw [final,final,← ret _ hu,← ret _ hv] at d
    rw [← ret _ hu,← ret _ hv]
    have diff : e u ≠ e v := g.inj.ne ne
    simp only [drops,decide_eq_true_eq] at d ⊢
    grind

end NR53.Ordinary.HI
