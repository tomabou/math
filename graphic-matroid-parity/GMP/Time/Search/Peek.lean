import GMP.Time.Search.Policy

/-!
# Reading a normalized calendar

When the first entry is live, the general sparse selector leaves
all later entries unread. Its exact charge and the saved state are
determined before the update.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

private theorem normalized {K X : Type} (test : X × K → Run Bool)
    (d : K) (x : X) (a : Array K) (i : ℕ)
    (inside : i ≤ a.size)
    (first : ∀ y, a[i]? = some y → (test (x,y)).1 = true)
    (bill : ∀ y, (test (x,y)).2 ≤ 233) :
    let z := Seek.pop test d ((x,a),i)
    z.1.1.1 = (x,a) ∧ Seek.key z.1 = a[i]? ∧ z.2 ≤ 253 := by
  obtain ⟨j,found,key,same,time⟩ := Seek.pop_spec test d x a inside
  have eq : i = j := by
    refine found.start.eq_or_lt.resolve_right fun lt => ?_
    have idx := lt.trans_le found.bound
    have bad := found.skipped i le_rfl lt
    simp only [Seek.guard,Array.getElem?_eq_getElem idx,Option.getD_some,
      first _ (Array.getElem?_eq_getElem idx)] at bad
    contradiction
  subst j
  have price := time 233 (fun _ _ => bill _)
  exact ⟨congrArg Prod.fst same,key,by simpa using price⟩

namespace Dock

variable {K Z X : Type} (P : Dock K Z X) (D : Channel K)

theorem fetch {q : Station Z} (inside : (P.opened q).1.2 ≤ (P.opened q).1.1.2.size)
    (first : ∀ y, (P.opened q).1.1.2[(P.opened q).1.2]? = some y →
      (D.test ((P.opened q).1.1.1.1,y)).1 = true) :
    let z := (P.device D).fetch q
    z.1.1 = (P.closed q).1 ∧
      (if z.1.2.1 then some z.1.2.2 else none) = (P.opened q).1.1.2[(P.opened q).1.2]? ∧
      z.2 ≤ (P.opened q).2 + (P.closed q).2 + 256 := by
  let c := (P.opened q).1
  let x := (c.1.1,c.2)
  let b := Seek.pop (test D) D.blank ((x,c.1.2),c.2)
  obtain ⟨same,key,tm⟩ := normalized (test D) D.blank x c.1.2 c.2 inside first
    (fun _ => D.cost _)
  have restore : P.restore b.1.1 = P.closed q := by
    unfold restore drop
    dsimp only [b]
    rw [same]
    rfl
  change (P.restore b.1.1).1 = _ ∧ Seek.key b.1 = _ ∧
    (P.opened q).2 + 0 + 1 + (b.2 + (P.restore b.1.1).2 + 1) + 1 ≤ _
  rw [restore]
  exact ⟨rfl,key,by have h : b.2 ≤ _ := tm; omega⟩

end Dock
end GMP.Search.Schedule
