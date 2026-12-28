import GMP.Time.Search.Device

/-!
# Refinement and cost of the implemented dispatch loop

The stopping computation and its measured cost share the recursive
calls. The projected result coincides with the event machine, and hence
with the original ordered scan if the local storage rules hold.
-/

namespace GMP.Search.Ordered.Device

open UMP.HI

variable {K Q X V S : Type} (M : Device K Q X V)

private theorem run_aux (n i bound : ℕ) (q : Q) (tag : HitMark V) (cold : tag.1 = false) :
    decode (Cost.untilFrom (fun j s => M.body (j,s)) n i (bound,q,tag)).1.2 =
      (M.machine.run n q).1 := by
  induction n generalizing i q tag with
  | zero => simp [Cost.untilFrom,Machine.run,decode,cold]
  | succ n ih =>
    rw [Cost.untilFrom,Machine.run]
    rcases h : M.fetch q with ⟨⟨t,flag,k⟩,cost⟩
    cases flag with
    | false =>
      simp [machine,body,one,consume,Cost.bind,Cost.branch,Cost.ret,h,miss,decode]
    | true =>
      rcases g : M.update (t,k) with ⟨⟨z,mark⟩,steps⟩
      cases hit : mark.1 with
      | false =>
        simp only [machine,body,one,consume,Cost.bind,Cost.branch,Cost.ret,
          h,g,hit,ite_true,Bool.false_eq_true,ite_false]
        have tail := ih (i+1) z mark hit
        have d : decode (z,mark) = .done z := by simp [decode,hit]
        rw [d]
        exact tail
      | true =>
        simp only [machine,body,one,consume,Cost.bind,Cost.branch,Cost.ret,
          h,g,decode,hit,ite_true,Meter.seq]

/-- The mathematical observer forgets only the scalar encoding of the
return flag. It keeps the search state even on a hit. -/
theorem run_eq (n : ℕ) (q : Q) : decode (M.run (n,q)).1 = (M.machine.run n q).1 :=
  M.run_aux n 0 n q M.miss rfl

theorem fetch_cost (q : Q) :
    let c := M.drain q
    let z := Cost.Seek.pop M.test M.defaultKey c.1
    (M.fetch q).2 = c.2 + z.2 + (M.restore z.1.1).2 + 2 := by
  simp only [fetch,save,Cost.bind]
  omega

theorem fetch_key (q : Q) :
    (if (M.fetch q).1.2.1 then some (M.fetch q).1.2.2 else none) =
      selected M.test M.defaultKey (M.drain q).1 := rfl

/-- A stopping iteration may spend the final allowance. Continuing
iterations pay all three loop operations from the potential. -/
def Pays (I : Q → Prop) (credit : Q → ℕ) (last : ℕ) : Prop :=
  1 ≤ last ∧ ∀ q, I q →
    let z := M.one q
    if z.1.2 then z.2 + 2 + credit z.1.1.1 ≤ credit q + last else
      z.2 + 3 + credit z.1.1.1 ≤ credit q ∧ I z.1.1.1

variable {M} {I : Q → Prop} {credit : Q → ℕ} {last : ℕ}

private theorem Pays.loop (paid : M.Pays I credit last)
    (n i bound : ℕ) (q : Q) (tag : HitMark V) (ok : I q) :
    let z := Cost.untilFrom (fun j s => M.body (j,s)) n i (bound,q,tag)
    z.2 + credit z.1.2.1 ≤ credit q + last := by
  induction n generalizing i q tag with
  | zero =>
    have := paid.1
    dsimp only [Cost.untilFrom]
    omega
  | succ n ih =>
    have step := paid.2 q ok
    simp only [Cost.untilFrom,body]
    by_cases done : (M.one q).1.2 = true
    ·
      simp only [done,ite_true] at step ⊢
      exact step
    ·
      simp only [done,Bool.false_eq_true,ite_false] at step ⊢
      have tail := ih (i+1) _ (M.one q).1.1.2 step.2
      exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left tail _).trans
        ((Nat.add_assoc _ _ _).symm.le.trans (Nat.add_le_add_right step.1 _)))

theorem Pays.cost (paid : M.Pays I credit last) (n : ℕ) {q : Q} (ok : I q) :
    (M.run (n,q)).2 + credit (M.run (n,q)).1.1 ≤ credit q + last :=
  paid.loop n 0 n q M.miss ok


variable [LinearOrder K] (M) (A : Grid K S V) (view : Q → S) (valid : Q → Prop)

/-- The concrete representation duties remaining at each callback.
No condition at all is imposed on the evolution of obsolete entries. -/
structure Storage : Prop where
  queue : ∀ ⦃q⦄, valid q → A.inv (view q) →
    Buffer A (view q) M.test M.defaultKey (M.drain q).1
  empty : ∀ ⦃q⦄, valid q → A.inv (view q) → (M.fetch q).1.2.1 = false →
    view (M.fetch q).1.1 = view q ∧ valid (M.fetch q).1.1
  step : ∀ ⦃q⦄, valid q → A.inv (view q) → (M.fetch q).1.2.1 = true →
    A.First (view q) (M.fetch q).1.2.2 →
    let t := decode (M.update ((M.fetch q).1.1,(M.fetch q).1.2.2)).1
    observe view t = A.act (M.fetch q).1.2.2 (view q) ∧ valid t.state

/-- Only the current prefix of the report stream must be supplied. -/
def Covers : Prop :=
  ∀ ⦃q⦄, valid q → A.inv (view q) → Offered A (view q) (pending (M.drain q).1)

variable {M A view valid}

theorem Storage.refines (H : M.Storage A view valid) (L : A.Law)
    (events : M.Covers A view valid) : Refines A M.machine view valid := by
  constructor
  · intro q t ok inv stop
    have pop := (H.queue ok inv).stops L inv (events ok inv)
    rw [← M.fetch_key] at pop
    cases flag : (M.fetch q).1.2.1 with
    | true => simp [machine,flag] at stop
    | false =>
      simp only [machine,flag,Bool.false_eq_true,ite_false,Prod.mk.injEq,true_and] at stop
      subst t
      simp only [flag,Bool.false_eq_true,ite_false] at pop
      have empty := H.empty ok inv flag
      exact ⟨empty.1,empty.2,pop⟩
  · intro q t k ok inv pick
    have pop := (H.queue ok inv).stops L inv (events ok inv)
    rw [← M.fetch_key] at pop
    cases flag : (M.fetch q).1.2.1 with
    | false => simp [machine,flag] at pick
    | true =>
      simp only [machine,flag,ite_true,Prod.mk.injEq,Option.some.injEq] at pick
      obtain ⟨rfl,rfl⟩ := pick
      simp only [flag,ite_true] at pop
      exact ⟨pop,H.step ok inv flag pop⟩

theorem Storage.scan_eq (H : M.Storage A view valid) (L : A.Law)
    (events : M.Covers A view valid) {fuel : ℕ} (enough : A.keys.length < fuel)
    {q : Q} (good : valid q) (inv : A.inv (view q)) :
    observe view (decode (M.run (fuel,q)).1) = scan A.act A.keys (view q) ∧
      valid (decode (M.run (fuel,q)).1).state := by
  rw [run_eq]
  exact (H.refines L events).correct L enough good inv

theorem Storage.scan_cost (H : M.Storage A view valid) (L : A.Law)
    (events : M.Covers A view valid)
    (work : M.Pays (fun q => valid q ∧ A.inv (view q)) credit last)
    {fuel : ℕ} (enough : A.keys.length < fuel)
    {q : Q} (good : valid q) (inv : A.inv (view q)) :
    let z := M.run (fuel,q)
    observe view (decode z.1) = scan A.act A.keys (view q) ∧
      valid (decode z.1).state ∧ z.2 + credit z.1.1 ≤ credit q + last := by
  have out := H.scan_eq L events enough good inv
  exact ⟨out.1,out.2,work.cost _ ⟨good,inv⟩⟩

end GMP.Search.Ordered.Device
