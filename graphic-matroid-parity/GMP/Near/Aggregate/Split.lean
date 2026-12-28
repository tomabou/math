import GMP.Near.Aggregate.Branch

/-!
# Two independent sources of amortized credit

A single call is made to precisely one handler. Both assertions
may persist from one aggregate request to the next.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Near.Bins

structure Side (Q T : Type) where
  data : Q
  valid : T → Prop
  bank : T → ℕ
  fee : ℕ
  peak : ℕ

variable {E Q T : Type}

def scope (g : Graph) (P : ℕ → Prop) (u i : ℕ) := contains g u i ∧ P i

def Side.Law (s : Side Q T) (t : Small E Q T) (e : E) (a : Reply) (c : Choice) (g : Graph)
    (P : ℕ → Prop) :=
  ∀ r : Entry, issued a r.1 r.2 → small g r.1 = true → ∀ v, s.valid v →
    let z := t.call ((((c,s.data),e),r),v)
    s.valid z.1.1 ∧ Union.Result (scope g P r.1) z.1.2 ∧
      z.2+s.bank z.1.1 ≤ s.bank v+s.fee+(if z.1.2 = 0 then 0 else s.peak)

structure Aligned (o : Job Choice (Active E)) (e : E) (g : Graph) (P : ℕ → Prop) : Prop where
  graph : ∀ v, o.valid v → v.1 = g
  read : ∀ v, o.valid v → payload v = e
  exact : ∀ r : Entry, issued o.a r.1 r.2 → small g r.1 = false →
    o.select r = scope g P r.1

def combine (o : Job Choice (Active E)) (s : Side Q T) (g : Graph) (P : ℕ → Prop) :
    Job (Ask Q) (Joint E T) where
  a := o.a
  q := (o.q,s.data)
  valid v := o.valid v.1 ∧ s.valid v.2
  bank v := o.bank v.1+s.bank v.2
  select r := scope g P r.1
  fee := o.fee+s.fee+2
  peak := o.peak+s.peak

private theorem charge {x y z r l a b c d : ℕ}
    (pay : x+y ≤ z+a+(if r = 0 then 0 else b)) :
    1+x+1+(l+y) ≤ l+z+(c+a+2)+(if r = 0 then 0 else d+b) := by
  by_cases yes : r = 0 <;> simp only [yes,ite_true,ite_false] at pay ⊢ <;> omega

private theorem charge' {x y z r l a b c d : ℕ}
    (pay : x+y ≤ z+a+(if r = 0 then 0 else b)) :
    1+x+1+(y+l) ≤ z+l+(a+c+2)+(if r = 0 then 0 else b+d) := by
  by_cases yes : r = 0 <;> simp only [yes,ite_true,ite_false] at pay ⊢ <;> omega

variable {a : Access E} {t : Small E Q T} {s : Side Q T} {g : Graph} {P : ℕ → Prop}
    {o : Job Choice (Active E)} {e : E}

theorem combine_law (first : o.Law (ordinary a)) (link : Aligned o e g P)
    (second : s.Law t e o.a o.q g P) : (combine o s g P).Law (hybrid a t) := by
  intro r seen v valid
  have graph := link.graph v.1 valid.1
  have source := link.read v.1 valid.1
  simp only [hybrid,dispatch,inspect,Cost.branch,Cost.read,combine,graph,show g.2.1[r.1]?.getD false = Near.small g r.1 from rfl]
  cases h : Near.small g r.1 with
  | true =>
    simp only [ite_true,direct,source,Job.cost]
    obtain ⟨after,answer,price⟩ := second r seen h _ valid.2
    exact ⟨⟨valid.1,after⟩,answer,charge price⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false,normal,Job.cost]
    obtain ⟨after,answer,price⟩ := first r seen _ valid.1
    rw [link.exact r seen h] at answer
    exact ⟨⟨after,valid.2⟩,answer,charge' price⟩

end GMP.Near.Aggregate
