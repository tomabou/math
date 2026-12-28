import GMP.Panels.ShortLaw

/-!
# An interrupted descent earns another start

The estimates charge exactly the orientation and labels selected by
the ordinary registry mutation. A unilateral empty-column test can
also interrupt a one-row descent.
-/

namespace GMP.Panels.Short.Protocol

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n : ℕ} {B : Board (Fin n)} {q : Directory S}
  {L : Guide B} {C : Catalog q n} {H : Tools S} {I : Inspect S}
  (P : Protocol L C H I)
  {u v : Front (Fin n)} {i j : Fin n} {s t : Desk S} {z : Alert}

structure Changed (u : Front (Fin n)) (s : Desk S) (t : Desk S) (cost : ℕ) : Prop where
  result : ∃ v, Fits C v t ∧ B.Accurate v ∧ P.rank v t < P.rank u s ∧
    cost + fund C v t + (C.price+80) ≤ fund C u s

theorem mutation (ok : Fits C v t) (acc : B.Accurate v)
    (spare : P.spare t.1 ≤ P.spare s.1) (less : v.mass < u.mass) {cost : ℕ}
    (paid : cost + potential C v t ≤ potential C u s + (C.price+29)) :
    P.Changed u s t cost := by
  have g := Nat.mul_le_mul_left (rate C) (show 2*v.mass+1+1 ≤ 2*u.mass by omega)
  rw [Nat.mul_succ,Nat.mul_succ] at g
  refine ⟨v,ok,acc,by unfold rank; omega,?_⟩
  unfold fund
  unfold rate at *
  omega

theorem prune (fit : Fits C u s) (acc : B.Accurate u) (ready : Ready L u i j)
    (pos : 0 < B.level i) (law : Plan L u i j z) (stop : z.1.1 < 4) :
    let r := react q (s,(B.level i,i.val,j.val),z.1)
    P.Changed u s r.1.1 r.2 := by
  have levels : C.level i = C.level j := by rw [P.levels]; exact ready.level
  rw [← P.levels]
  cases law with
  | left tag empty =>
    obtain ⟨ok,paid⟩ := fit.discard ready.pending.1
    simp [react,branch,Cost.eq,tag,rejected,ret]
    exact P.mutation ok (acc.erase pos empty) (P.discard _ _ fit.service i ready.pending.1)
      (u.mass_erase i ready.pending.1) (by omega)
  | right tag empty =>
    obtain ⟨ok,paid⟩ := fit.discard ready.pending.2
    simp [react,branch,Cost.eq,tag,levels,rejected,ret]
    exact P.mutation ok (acc.erase (ready.level ▸ pos) empty)
      (P.discard _ _ fit.service j ready.pending.2)
      (u.mass_erase j ready.pending.2) (by omega)
  | join tag diff cert =>
    obtain ⟨reach,req⟩ := ready.both diff
    obtain ⟨ok,paid⟩ := fit.unite req levels
    have good := acc.balance pos (.inl reach) cert
    have spare := P.spare_unite fit req levels
    rcases tag with tag|tag <;> simp [react,branch,Cost.eq,tag,rejected,ret] <;>
      exact P.mutation ok good spare (u.balance_mass req.2.2) (by omega)
  | descend code | single code | live code | independent code =>
    rw [code] at stop
    simp at stop

theorem repaired (fit : Fits C u s) (acc : B.Accurate u) {ticket : Issue}
    (old : P.unresolved s.1 ticket) (ok : L.justified ticket) :
    let r := H.repair.run (s.1,ticket)
    P.Changed u s (r.1,s.2) r.2 := by
  obtain ⟨g,drop,cost⟩ := P.repair _ _ fit.service ticket old ok
  refine ⟨u,⟨fit.roster,g,fit.same⟩,acc,by dsimp only [rank]; omega,?_⟩
  dsimp only [fund,potential]
  omega

end GMP.Panels.Short.Protocol
