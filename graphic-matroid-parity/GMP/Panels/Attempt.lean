import GMP.Panels.React

/-!
# A paid nontrivial comparison

The price includes the classification, searches, decision, mutation
and label maintenance. Decreasing the potential is the only credit
used to pay for variable list sizes.
-/

namespace GMP.Panels.Dispatch

open GMP.Cost Colors

variable {S : Type} {n : ℕ} {D : Service S} {C : Catalog D.directory n}
  {B : Board (Fin n)} {u : Front (Fin n)} {i j : Fin n} {s : Desk S}
  {z : Response S}

theorem Resolved.apply (result : Resolved D B u i j C z) (fit : Fits C u s)
    (acc : B.Accurate u) (eq : C.level = B.level)
    (reach : B.Reach i j) (req : u.Request i j) (pos : 0 < B.level i) :
    let w := (z.2.1,s.2)
    Settled B C u i j w (react D.directory (w,(B.level i,z.1),z.2.2)) (C.price + 29) := by
  obtain ⟨valid,a,b,order,pair,e,law,code⟩ := result
  have g : Fits C u (z.2.1,s.2) := ⟨fit.roster,valid,fit.same⟩
  dsimp only
  rw [pair]
  rcases order with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a b
  · rw [← eq]
    exact react_spec g acc eq (.inl reach) req pos law code
  · rw [reach.level,← eq]
    exact (react_spec g acc eq (.inr reach) req.reverse (reach.level ▸ pos)
      law code).reverse reach.level.symm

/-- The service sees the lower depth. A mutation receives the current
depth. Its subtraction by one is charged explicitly. -/
theorem Supports.attempt (svc : Supports D B C) (fit : Fits C u s)
    (acc : B.Accurate u) (reach : B.Reach i j) (req : u.Request i j) (pos : 0 < B.level i) :
    Settled B C u i j s (Dispatch.attempt D (s,B.level i,i.val,j.val)) (7*C.price+59) := by
  let z := Dispatch.probe D (s.1,keys B i j)
  let w := (z.1.2.1,s.2)
  let p := react D.directory (w,(B.level i,z.1.1),z.1.2.2)
  obtain ⟨out,paid⟩ := svc.probe fit.service acc reach req pos
  obtain ⟨v,ok,verdict,cost⟩ := out.apply fit acc svc.levels reach req pos
  refine ⟨v,ok,verdict,?_⟩
  change 1 + (z.2 + p.2 + 1) + 1 + potential C v p.1.1 ≤ potential C u s + _
  change p.2 + potential C v p.1.1 ≤ potential C u w + _ at cost
  change z.2 + C.credit u z.1.2.1 ≤ _ at paid
  dsimp only [potential,w] at *
  omega

end GMP.Panels.Dispatch
