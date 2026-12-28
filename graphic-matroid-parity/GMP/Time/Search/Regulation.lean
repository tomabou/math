import GMP.Time.Search.PriceKey

/-!
# Closing the storage and time obligations of the sparse dispatcher

The loop invariant on continuing iterations is obtained from the
ordered-scan theorem. No assumption is made about a later live
contact retaining a mark after the selected one is processed.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change

variable {K Z X : Type} [LinearOrder K] {P : Dock K Z X} {D : Channel K}
  {n m k budget : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {A : Layout K n m} {I : Station Z → Prop} {R : Station Z → ℕ}
  {q : Station Z} {M : Device K (Station Z) X (Node n m)}

def allowance (budget : ℕ) := budget + 320

theorem Fetched.paid (h : Fetched G s A I R budget q M) (law : A.Law)
    (inv : A.inv (q.view G s))
    (pick : (M.fetch q).1.2.1 = true → A.First (q.view G s) (M.fetch q).1.2.2) :
    let z := M.one q
    if z.1.2 then z.2 + 2 + z.1.1.1.price G s R ≤ q.price G s R + allowance budget else
      z.2 + 3 + z.1.1.1.price G s R ≤ q.price G s R ∧
        I z.1.1.1 ∧ A.inv (z.1.1.1.view G s) := by
  cases e : (M.fetch q).1.2.1 with
  | false =>
    have cost := h.quiet e
    simp only [Device.one,Cost.bind,Device.consume,branch,ret,e,Bool.false_eq_true,ite_false,
      ite_true,allowance]
    omega
  | true =>
    obtain ⟨first,eq,ok,work⟩ := h.take e (pick e)
    let b := M.update ((M.fetch q).1.1,(M.fetch q).1.2.2)
    cases flag : b.1.2.1 with
    | false =>
      dsimp only [b] at flag
      simp only [Device.one,Cost.bind,Device.consume,branch,ret,e,ite_true,flag,
        Bool.false_eq_true,ite_false] at work ⊢
      simp only [Device.decode,flag,Bool.false_eq_true,ite_false,observe] at eq
      exact ⟨by omega,ok,(law.advance inv (pick e) eq.symm).1⟩
    | true =>
      dsimp only [b] at flag
      simp only [Device.one,Cost.bind,Device.consume,branch,ret,e,ite_true,flag,allowance]
        at work ⊢
      omega

namespace Policy

variable (h : Policy P G s k A I R budget) (d : Matches D G s k A)
include h d

theorem storage : ((P.device D).lift (Names.decode n m)).Storage A (Station.view G s) I where
  queue _ a r := h.buffer d a r
  empty _ a r _ := ⟨(h.fetched d a r).view,(h.fetched d a r).keep⟩
  step _ a r hit first := by
    obtain ⟨_,good,ok,_⟩ := (h.fetched d a r).take hit first
    dsimp only
    rw [Device.state_decode]
    exact ⟨good,ok⟩

theorem pays (offers : ∀ q, I q → A.inv (q.view G s) → Offered A (q.view G s) (P.pending q)) :
    ((P.device D).lift (Names.decode n m)).Pays
      (fun q => I q ∧ A.inv (q.view G s)) (Station.price G s R) (allowance budget) := by
  refine ⟨by unfold allowance; omega,?_⟩
  rintro q ⟨a,r⟩
  exact (h.fetched d a r).paid d.law r (h.pick d a r (offers q a r))

end Policy
end GMP.Search.Schedule
