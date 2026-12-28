import GMP.Mutual.Eligible

/-!
# Existence of sparse probe responses on both sides of a comparison
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset
open Harmonic GMP.Local

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {C E : SignalSpace n m}

open Sum
open scoped Classical Matrix

open Face.Stair

variable {J K : h.Peak} {p : h.Loose} {g : h.Group}
  {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug}
  {A L X Y : SignalSpace n m} {d : ℕ}

namespace Bag

variable {h} (B : h.Bag)

theorem sparse_version (run : Change.Lineage G.matrix s t h.code) (unused : B.Unused c₁)
    (ok : B.OpenProbe c₁) : ∃ o X, B.SparseVersion c₁ o X := by
  cases unused with
  | source z free => exact ⟨_,_,B.zero_version rfl⟩
  | enter g j issued new =>
    rcases g with J|p
    · by_cases hit : 0 < B.count (inl J) ∧ j = B.count (inl J)+1
      · obtain ⟨busy,rfl⟩ := hit
        obtain ⟨y,read⟩ := h.readable_exists (h.peak J).1 B.lit (B.busy_used busy)
        exact ⟨_,_,B.successor run busy (ok rfl) read⟩
      exact ⟨_,_,B.unused_pin new hit⟩
    exact ⟨_,_,B.zero_version rfl⟩
  | leave d b new =>
    obtain ⟨g,j,q,live,copy⟩ := d
    rcases g with J|p
    · rcases q with _|x
      · exact ⟨_,_,B.empty_symbol J j b live.2.1⟩
      by_cases busy : 0 < B.count (inl J)
      · exact ⟨_,B.sparse_exit run (J := J) (x := x) busy copy new
          ((B.exit_permitted copy b).mp ok) b⟩
      exact ⟨_,_,B.vacant_exit (Nat.eq_zero_of_not_pos busy) j _⟩
    exact ⟨_,_,B.zero_version rfl⟩

theorem two_sided (run : Change.Lineage G.matrix s t h.code)
    (l : B.Unused c₁) (r : B.Unused c₂) (tie : h.age c₁ + h.age c₂ = 2*k+1)
    (ok : B.OpenProbe c₁) (ok' : B.OpenProbe c₂)
    (diff : Separated (h.terminalShell c₁) (h.terminalShell c₂)) :
    ∃ X Y : SignalSpace n m, (univ.filter fun x => X x ≠ (0:Bit)).card ≤ 2 ∧
      (univ.filter fun x => Y x ≠ (0:Bit)).card ≤ 2 ∧
      B.table c₁ c₂ = B.entryWith c₁ c₂ X Y := by
  obtain ⟨o,X,v⟩ := B.sparse_version run l ok
  obtain ⟨p,Y,w⟩ := B.sparse_version run r ok'
  refine ⟨_,_,v.small,w.small,B.combined_value run l r tie v.ver w.ver ?_⟩
  intro J left right
  rcases v.shell with no|u
  · cases (no.symm.trans left)
  rcases w.shell with no|a
  · cases (no.symm.trans right)
  exact diff J (u.symm.trans left) (a.symm.trans right)

theorem one_sided (run : Change.Lineage G.matrix s t h.code)
    (l : B.Unused c₁) (r : B.Unused c₂) (tie : h.age c₁ + h.age c₂ = 2*k+1)
    (ok : B.OpenProbe c₁) :
    ∃ X : SignalSpace n m, (univ.filter fun x => X x ≠ (0:Bit)).card ≤ 2 ∧
      B.table c₁ c₂ = B.entryWith c₁ c₂ X (B.offset c₂) := by
  obtain ⟨o,X,v⟩ := B.sparse_version run l ok
  exact ⟨_,v.small,B.combined_value run l r tie v.ver .full (fun _ _ e => by cases e)⟩

end Bag
end GMP.Panels.FrozenChart
