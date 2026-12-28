import GMP.Shortcut.Full

/-!
# A concrete cost limit independent of the continuation

For a fixed cutoff, the observer is a total executable prefix.
Every input of at most that many pairs yields the complete answer,
including its chronological events. The same explicit limit on the
prefix length also applies when the observer requests more work.
-/

namespace GMP.Shortcut

open GMP.Execution

private theorem prepend (x : GMP.Input) (r : ℕ) (f : Check) (fs : List Check)
    (a b : ℕ) (bits : Answer) (flag : Bool)
    (first : (f.eval x).1 = ((x,bits),flag))
    (cost : (f.eval x).2.length + 2 ≤ a*r)
    (tail : (probe fs x).2.length ≤ b*r) :
    (probe (f :: fs) x).2.length ≤ (a+b)*r := by
  rw [probe,Nat.add_mul]
  generalize f.eval x = t at first cost ⊢
  obtain ⟨⟨⟨y,v⟩,c⟩,es⟩ := t
  have same : y = x := congrArg (fun p => p.1.1) first
  subst y
  change es.length + 2 ≤ a*r at cost
  cases c <;> simp only [Bool.false_eq_true,ite_false,ite_true,
    List.length_append,List.length_cons,List.length_nil] <;> omega

def limit (L n m : ℕ) := (5 + Enumerate.factor L) * Screen.overhead n m

variable {n m : ℕ} (L : ℕ) (G : Instance (Fin n) (Fin m))

/-- All attempted tests, including their dispatch events. -/
theorem price : (probe (tests L) (GMP.encode G)).2.length ≤ limit L n m := by
  obtain ⟨_,_,a,t⟩ := Screen.front_spec G
  obtain ⟨_,_,⟨_,_,_,b⟩,u⟩ := SpanCheck.front_spec false G
  obtain ⟨_,_,⟨_,_,_,c⟩,v⟩ := SpanCheck.front_spec true G
  obtain ⟨_,_,d,w⟩ := Enumerate.front_spec L G
  have nil : (probe [] (GMP.encode G)).2.length ≤ 0 * Screen.overhead n m := by
    simp [probe]
  have last := prepend _ _ (Enumerate.front L) [] (Enumerate.factor L) 0 _ _ d w nil
  have third := prepend _ _ (SpanCheck.front true) _ 2 _ _ _ c v last
  have second := prepend _ _ (SpanCheck.front false) _ 2 _ _ _ b u third
  have top := prepend _ _ Screen.front _ 1 _ _ _ a (by rw [one_mul]; exact t) second
  rw [show 1+(2+(2+(Enumerate.factor L+0))) = 5 + Enumerate.factor L by omega] at top
  exact top

/-- The four tests alone give a checked, executable answer on every
valid input with at most L pairs. A single log works for every choice
of the program that follows them. -/
theorem complete {a : Array ℕ} (h : Endpoints.Valid n m a) (short : m ≤ L) :
    ∃! z : Log Answer, probe (tests L) (n,a) = (.inl z.1,z.2) ∧
      z.1.size = m ∧ (Endpoints.graph h).Maximum (GMP.decode m z.1) ∧
      z.2.length ≤ limit L n m ∧
      ∀ p : GraphicCode, (compile (tests L) p).Executes (n,a) z := by
  have done := small L (Endpoints.graph h) short
  have cost := price L (Endpoints.graph h)
  rw [Endpoints.roundtrip h] at done cost
  obtain ⟨z,answer,len,best,runs⟩ := done
  rw [answer] at cost
  refine ⟨z,⟨answer,len,best,cost,runs⟩,?_⟩
  intro y hy
  have e : ((Sum.inl y.1 : Outcome),y.2) = (Sum.inl z.1,z.2) := hy.1.symm.trans answer
  exact Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2

end GMP.Shortcut
