import GMP.Time.Search.Budget

/-!
# Interpreting integer endpoint identifiers

An actual program uses a fixed type of scalar identifier at all input
sizes. The analysis may read the same identifiers as the vertices of an
input-dependent HI instance. The interpretation never changes a branch,
a memory update, or a cost. In particular it requires no calls to a
conversion routine during the run.
-/

namespace GMP.Search.Ordered

variable {K Q X Y V W : Type} (f : V → W)

def endpoint (a : HitMark V) : HitMark W := (a.1,a.2.1,f a.2.2.1,f a.2.2.2)
def marked (a : Marked Q V) : Marked Q W := (a.1,endpoint f a.2)

private theorem iter {A B : Type} (map : A → B)
    (a : ℕ × A → Cost.Run (A × Bool)) (b : ℕ × B → Cost.Run (B × Bool))
    (step : ∀ i x, b (i,map x) = ((map (a (i,x)).1.1,(a (i,x)).1.2),(a (i,x)).2))
    (n i : ℕ) (x : A) :
    Cost.untilFrom (fun j y => b (j,y)) n i (map x) =
      let z := Cost.untilFrom (fun j y => a (j,y)) n i x
      (map z.1,z.2) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [Cost.untilFrom,Cost.untilFrom,step]
    cases hit : (a (i,x)).1.2 with
    | true => simp only [ite_true]
    | false => simp only [Bool.false_eq_true,ite_false,ih]

namespace Device

variable (D : Device K Q X V)

/-- Interpret the endpoint fields of a return value. The mutable
state, the buffer and the read-only tests are unchanged. -/
def lift : Device K Q X W where
  defaultKey := D.defaultKey
  defaultVertex := f D.defaultVertex
  drain := D.drain
  test := D.test
  restore := D.restore
  update z := (marked f (D.update z).1,(D.update z).2)

theorem lift_one (q : Q) :
    (D.lift f).one q =
      let z := D.one q
      ((marked f z.1.1,z.1.2),z.2) := by
  have h : (D.lift f).fetch q = D.fetch q := rfl
  simp only [one,Cost.bind,h,consume,Cost.branch,Cost.ret]
  cases e : (D.fetch q).1.2.1 <;> rfl

theorem lift_body (i : ℕ) (x : ℕ × Marked Q V) :
    (D.lift f).body (i,x.1,marked f x.2) =
      let z := D.body (i,x)
      (((z.1.1.1,marked f z.1.1.2),z.1.2),z.2) := by
  simp only [body,marked,lift_one]

theorem lift_run (x : ℕ × Q) :
    (D.lift f).run x = (marked f (D.run x).1,(D.run x).2) := by
  have h := iter (fun t : ℕ × Marked Q V => (t.1,marked f t.2)) D.body (D.lift f).body
    (D.lift_body f) x.1 0 (x.1,x.2,D.miss)
  exact congrArg (fun z : Cost.Run (ℕ × Marked Q W) => (z.1.2,z.2)) h

end Device

namespace Rounds

variable (E : Rounds Q X Y V)

def lift : Rounds Q X Y W :=
  ⟨E.lower.lift f,E.upper.lift f,E.enter,E.bridge⟩

theorem lift_grow (x : Ticket Q) :
    (E.lift f).grow x = (((E.grow x).1.1,marked f (E.grow x).1.2),(E.grow x).2) := by
  simp only [grow,lowerCall,lowerStart,Cost.bind,Cost.keep,lift,Device.lift_run]

theorem lift_join (x : Ticket Q) :
    (E.lift f).join x = (marked f (E.join x).1,(E.join x).2) := by
  simp only [join,upperStart,Cost.bind,Cost.keep,lift,Device.lift_run]

theorem lift_round (x : Ticket Q) :
    (E.lift f).round x = (marked f (E.round x).1,(E.round x).2) := by
  simp only [round,Cost.bind,lift_grow,finish,Cost.branch,Cost.ret,lift_join]
  cases hit : (E.grow x).1.2.2.1 <;> simp [marked,endpoint,hit]

theorem lift_body (i : ℕ) (x : Daily Q V) :
    (E.lift f).body (i,x.1,marked f x.2) =
      let z := E.body (i,x)
      (((z.1.1.1,marked f z.1.1.2),z.1.2),z.2) := by
  simp only [body,marked,lift_round,endpoint]

theorem lift_run (x : ℕ × Dims × Q) :
    (E.lift f).run x = (marked f (E.run x).1,(E.run x).2) := by
  have h := iter (fun t : Daily Q V => (t.1,marked f t.2)) E.body (E.lift f).body
    (E.lift_body f) x.1 0 (x.2.1,x.2.2,E.lower.miss)
  exact congrArg (fun z : Cost.Run (Daily Q W) => (z.1.2,z.2)) h

end Rounds
end GMP.Search.Ordered

