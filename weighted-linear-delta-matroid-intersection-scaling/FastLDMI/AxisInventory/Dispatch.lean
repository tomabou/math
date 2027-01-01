import FastLDMI.AxisInventory.Coverage
import FastLDMI.Audit.Field.Matched

/-! Using precomputed width registers in right injections and sum dispatch. -/

namespace FastLDMI.AxisInventory
open LDMI Audit.FieldCheck

variable {K W A B I J : Type} {o : Ops K W} {f : A → B} {D : Dimensions}

open Audit.FieldCheck.Offset

/-- Storage and spare temporary moves are both available. -/
def Equipped (D : Dimensions) (p : Code o f) := Ready D p ∧ attached p.control = true

variable {g : A → I ⊕ J} {u : A × I → B} {v : A × J → B}
  {p : Code o g} {l : Code o u} {r : Code o v}

/-- Invert a constructor certificate without inspecting a value function. -/
private def immediate (D : Dimensions) (p : Code o f) : Prop :=
  match p with
  | .atom a => preparedAtom D a
  | .casesSum (C := I) p l r => Stored D I ∧ Ready D p ∧ Ready D l ∧ Ready D r
  | _ => True

private theorem invert {p : Code o f} (h : Ready D p) : immediate D p := by
  cases h with
  | atom a e => exact e
  | casesSum _ _ _ z a b c => exact ⟨z,a,b,c⟩
  | _ => trivial

theorem branch (e : Equipped D (Code.casesSum p l r)) :
    Stored D I ∧ copy p.control = true ∧ Equipped D p ∧ Equipped D l ∧ Equipped D r := by
  obtain ⟨a,b,c,d⟩ := attached_at e.2
  have t : Stored D I ∧ Ready D p ∧ Ready D l ∧ Ready D r := invert e.1
  exact ⟨t.1,a,⟨t.2.1,b⟩,⟨t.2.2.1,c⟩,t.2.2.2,d⟩

theorem inject (e : Ready D (Code.atom (Atom.right (o := o) (A := I) (B := J)))) :
    ∃ slot, ∀ (a : Axis I) (b : Axis J) (j : J),
      (a.sum b).address (.inr j) = (prepare D).value slot + b.address j := by
  have s : Stored D I := invert e
  obtain ⟨slot,h⟩ := s
  exact ⟨slot,fun a b j => (right a b j).trans (congrArg (· + b.address j) (h a))⟩

/-- Reuse the preassigned register. The equality is a proof and cannot be an
operational test. A left copy or right subtraction uses the same word. -/
def choose (a : Axis I) (b : Axis J) (n : ℕ) (e : a.size = n)
    (l : Code o u) (r : Code o v) (x : A) (i : I ⊕ J) : MM.Result B :=
  if h : (a.sum b).address i < n then
    let s := l.run (x,first a b i (by rwa [e]))
    ⟨s.value,1+1+1+s.time⟩
  else
    let s := r.run (x,second a b i (by rwa [e]))
    ⟨s.value,1+1+1+s.time⟩

theorem choose_eq (a : Axis I) (b : Axis J) (n : ℕ) (e : a.size = n)
    (l : Code o u) (r : Code o v) (x : A) :
    choose a b n e l r x = select a b l r x := by
  subst n
  rfl

theorem recover (a : Axis I) (b : Axis J) (n : ℕ) (e : a.size = n) (i : I ⊕ J) :
    (∀ h : (a.sum b).address i < n, a.address (first a b i (by rwa [e])) =
      (a.sum b).address i) ∧
    (∀ h : ¬ (a.sum b).address i < n, b.address (second a b i (by rwa [e])) =
      (a.sum b).address i - n) := by
  subst n
  exact ⟨copy_word a b i,subtract a b i⟩

/-- Inline the producer of the discriminant. The sequence case omits
its temporary move. -/
private def feed {C : Type} {z : A → C} (p : Code o z) (x : A) (k : C → MM.Result B) : MM.Result B :=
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

def runBranch (a : Axis I) (b : Axis J) (n : ℕ) (h : a.size = n)
    (p : Code o g) (l : Code o u) (r : Code o v) (x : A) : MM.Result B :=
  feed p x (choose a b n h l r x)

private theorem same (a : Axis I) (b : Axis J) (n : ℕ) (h : a.size = n)
    (p : Code o g) (l : Code o u) (r : Code o v) (x : A) :
    runBranch a b n h p l r x = dispatch a b p l r x := by
  rw [runBranch,choose_eq]
  rfl

/-- A single static slot suffices at this site, for all inputs and all
axis representations of the two index types. -/
theorem runBranch_ok (h : Equipped D (Code.casesSum p l r)) :
    ∃ slot, ∀ a : Axis I, ∃ e : a.size = (prepare D).value slot,
      ∀ (b : Axis J) (x : A), let s := (Code.casesSum p l r).run x
                              runBranch a b ((prepare D).value slot) e p l r x =
                                ⟨s.value,s.time⟩ := by
  obtain ⟨⟨slot,e⟩,q,_⟩ := branch h
  exact ⟨slot,fun a => ⟨e a,fun b x => (same a b _ (e a) p l r x).trans
      (dispatch_ok a b q l r x)⟩⟩

end FastLDMI.AxisInventory
