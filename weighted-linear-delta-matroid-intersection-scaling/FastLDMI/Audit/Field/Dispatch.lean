import FastLDMI.Audit.Field.Offset

/-! A comparison, a branch and a scalar copy or subtraction. The
comparison reuses the instruction slot of an omitted temporary move.
The arms remain the original closed programs. -/
namespace FastLDMI.Audit.FieldCheck.Offset
open LDMI

variable {K W A B C I J : Type} {o : Ops K W} {f : A → B} {g : A → I ⊕ J}
  {u : A × I → C} {v : A × J → C}

private def feed (p : Code o f) (x : A) (k : B → MM.Result C) : MM.Result C :=
  match p with
  | .atom .skip => k x
  | .seq l r =>
    let t := l.run x
    let s := r.run t.value
    let z := k s.value
    ⟨z.value,t.time+s.time+z.cost⟩
  | a =>
    let t := a.run x
    let z := k t.value
    ⟨z.value,t.time+z.cost⟩

private theorem feed_ok {p : Code o f} (h : copy p.control = true)
    (x : A) (k : B → MM.Result C) :
    let r := feed p x k
    let t := p.run x
    r.value = (k t.value).value ∧ r.cost+1 = t.time+(k t.value).cost := by
  cases p with
  | atom a =>
    cases a <;> try contradiction
    exact ⟨rfl,Nat.add_comm _ _⟩
  | seq l r =>
    change _ ∧ (_ + _ + _ + 1) = (_ + 1 + _) + _
    simp only [Code.run]
    exact ⟨rfl,by omega⟩
  | _ => contradiction

def select (a : Axis I) (b : Axis J) (l : Code o u) (r : Code o v)
    (x : A) (i : I ⊕ J) : MM.Result C :=
  if e : (a.sum b).address i < a.size then
    let s := l.run (x,first a b i e)
    ⟨s.value,1+1+1+s.time⟩
  else
    let s := r.run (x,second a b i e)
    ⟨s.value,1+1+1+s.time⟩

def dispatch (a : Axis I) (b : Axis J) (p : Code o g) (l : Code o u) (r : Code o v)
    (x : A) : MM.Result C := feed p x (select a b l r x)

theorem dispatch_ok (a : Axis I) (b : Axis J) {p : Code o g} (h : copy p.control = true)
    (l : Code o u) (r : Code o v) (x : A) :
    let s := (Code.casesSum p l r).run x
    dispatch a b p l r x = ⟨s.value,s.time⟩ := by
  have t := feed_ok h x (select a b l r x)
  generalize w : feed p x (select a b l r x) = y at t
  unfold dispatch
  rw [w]
  dsimp only at t
  cases e : (p.run x).value with
  | inl i =>
    rw [e] at t
    simp only [Code.run,e,select,dif_pos (start a b i),first] at t ⊢
    obtain ⟨a,b⟩ := t
    rw [← a,← show y.cost = (p.run x).time + 2 + (l.run (x,i)).time from by omega]
  | inr i =>
    rw [e] at t
    simp only [Code.run,e,select,dif_neg (endAt a b i),second] at t ⊢
    obtain ⟨a,b⟩ := t
    rw [← a,← show y.cost = (p.run x).time + 2 + (r.run (x,i)).time from by omega]

end FastLDMI.Audit.FieldCheck.Offset
