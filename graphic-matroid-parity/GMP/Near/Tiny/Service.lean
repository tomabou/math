import GMP.Near.Tiny.Catalog

/-!
# Same ledger before and after every direct call
-/

namespace GMP.Near.Tiny

variable {E : Type} {k C F : ℕ} {rev : Bool} {a : Bins.Access E} {g : Bins.Gate E}
    {S : Bins.Snapshot E} {e : E} {y : Bins.Feed} {z : Bins.Depot} {d : Shape}
    {x : Kit} {w : Register} {U : Short.Menu} {c : Bins.Cuts}
    {j : Aggregate.Choice} {cols : Short.Columns}

theorem Present.side_valid (h : Present d x w.1) (ok : Stable d x S (close w)) :
    (side S w.1 cols C F).valid w := by
  rw [← h.1,← h.2] at ok
  exact ⟨rfl,ok.2⟩

private theorem adapt {t : Aggregate.Small E Short.Columns Register} {P : ℕ → Prop}
    (answer : ∀ v, Certified k y z c U v →
      Aggregate.DirectLaw (side S v cols C F) t e j y.1.1 P) :
    Aggregate.DirectLaw ((ledger k y z d x C F).side U c S cols) t e j y.1.1 P := by
  intro r hr sm w hw
  change Present d x w.1 ∧ Certified k y z c U w.1 ∧ Stable d x S (close w) at hw
  obtain ⟨h,cert,ok⟩ := hw
  obtain ⟨after,witness,cost⟩ := answer _ cert r hr sm w (h.side_valid ok)
  have post := h.stable after
  have same := after.1
  rw [h.charge,h.charge] at cost
  refine ⟨⟨?_,?_,post⟩,witness,cost⟩
  · exact (congrArg (Present d x) same).mpr h
  exact (congrArg (Certified k y z c U) same).mpr cert

theorem service {i : ℕ} {f : Bool} {s : Source i} {q : Near.Row i} {P : ℕ → Prop}
    (resp : Responds k rev a C F) (names : Bins.Honors (z,c) S a) (valid : S.valid e)
    (menu : Short.Matches f s q y.1.2 U S j P) (tour : Short.Exact f s q y.1.2 rev cols) :
    Catalog.Direct (catalog k rev a g) (ledger k y z d x C F) U c S e cols j s q y.1.1 P :=
  Catalog.within_of_direct
    (adapt (t := direct k rev a) (fun _ h => h.law resp names valid menu.valid menu.ref cols))
    (menu.small tour)

end GMP.Near.Tiny
