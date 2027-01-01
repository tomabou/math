import FastLDMI.MM.Core

/-!
A small typed language for a multiplication node and its finite coefficient
tables. The function in the index of `Code` is determined by the constructor.
There is no primitive for applying a supplied Lean function, a matrix product,
an integer-to-field conversion or a user-selected amount of work.
-/

namespace FastLDMI.MM

inductive Code (F : Type) [Zero F] [One F] [Add F] [Sub F] [Mul F] :
    {A B : Type} → (A → B) → Type 1 where
  | arg {A : Type} : Code F (@id A)
  | fst {A B : Type} : Code F (@Prod.fst A B)
  | snd {A B : Type} : Code F (@Prod.snd A B)
  | zero {A : Type} : Code F (fun _ : A => (0 : F))
  | one {A : Type} : Code F (fun _ : A => (1 : F))
  | add : Code F (fun z : F × F => z.1 + z.2)
  | sub : Code F (fun z : F × F => z.1 - z.2)
  | mul : Code F (fun z : F × F => z.1 * z.2)
  | extent {A : Type} (n : Nat) : Code F (fun _ : A => Bound.given n)
  | joinIdx {a h : Nat} : Code F (@join a h)
  | highIdx {a h : Nat} : Code F (@high a h)
  | lowIdx {a h : Nat} : Code F (@low a h)
  | rows {a b c h : Nat} : Code F (@Stack.rows a b c h)
  | cols {a b c h : Nat} : Code F (@Stack.cols a b c h)
  | mid {a b c h : Nat} : Code F (@Stack.mid a b c h)
  | parent {a b c h : Nat} : Code F (@Stack.parent a b c h)
  | tipIndex {a b c : Nat} : Code F (@Stack.tipIndex a b c)
  | read {B : Type} {n : Nat} : Code F (fun z : (Fin n → B) × Fin n => z.1 z.2)
  | clip {B : Type} {m n : Nat} : Code F (@clipped B m n)
  | pair {A B C : Type} {f : A → B} {g : A → C} :
      Code F f → Code F g → Code F (fun x => (f x,g x))
  | seq {A B C : Type} {f : A → B} {g : B → C} :
      Code F f → Code F g → Code F (fun x => g (f x))
  | tab {A B : Type} {n : Nat} {bound : A → Bound n} {f : A × Fin n → B} :
      Code F bound → Code F f → Code F (fun x i => f (x,i))
  | sum {A : Type} {n : Nat} {bound : A → Bound n} {f : A × Fin n → F} :
      Code F bound → Code F f → Code F (fun x => total fun i => f (x,i))
  /-- Fixed finite syntax used to initialize coefficient arrays. -/
  | pack {A B : Type} {n : Nat} {f : Fin n → A → B} :
      (∀ i, Code F (f i)) → Code F (fun x i => f i x)

namespace Code
variable {F A B : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]

/-- The interpreter. A pair stores two reference or scalar slots. Sequencing
binds one intermediate result. Joining digits uses a multiply and an add.
The guarded cases load a tag or compare an index, branch and fetch one word.
The literal lengths of fixed packs are read exactly once. -/
def run {A B : Type} {f : A → B} (p : Code F f) (x : A) : Result B :=
  match p with
  | .arg => ⟨x,1⟩
  | .fst => ⟨x.1,1⟩
  | .snd => ⟨x.2,1⟩
  | .zero => ⟨0,1⟩
  | .one => ⟨1,1⟩
  | .add => ⟨x.1 + x.2,1⟩
  | .sub => ⟨x.1 - x.2,1⟩
  | .mul => ⟨x.1 * x.2,1⟩
  | .extent n => ⟨Bound.given n,1⟩
  | .joinIdx => ⟨join x,1+1⟩
  | .highIdx => ⟨high x,1⟩
  | .lowIdx => ⟨low x,1⟩
  | .rows => ⟨x.rows,1+1+1⟩
  | .cols => ⟨x.cols,1+1+1⟩
  | .mid => ⟨x.mid,1+1+1⟩
  | .parent => ⟨x.parent,1+1+1⟩
  | .tipIndex => ⟨x.tipIndex,1+1+1⟩
  | .read => ⟨x.1 x.2,1⟩
  | .clip => ⟨clipped x,1+1+1⟩
  | .pair u v =>
    let a := u.run x
    let b := v.run x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := u.run x
    let b := v.run a.value
    ⟨b.value,a.cost+b.cost+1⟩
  | .tab d u =>
    let b := d.run x
    let z := tabulate b.value fun i => u.run (x,i)
    ⟨z.value,b.cost+z.cost⟩
  | .sum d u =>
    let b := d.run x
    let z := addUp b.value fun i => u.run (x,i)
    ⟨z.value,b.cost+z.cost⟩
  | @pack _ _ _ _ _ _ _ _ n _ p =>
    let z := tabulate (Bound.given n) fun i => (p i).run x
    ⟨z.value,1+z.cost⟩

/-- A closed form for cost, proved below to coincide with the interpreter.
It does not take a field input. -/
def work {A B : Type} {f : A → B} (p : Code F f) : Nat :=
  match p with
  | .arg | .fst | .snd | .zero | .one | .add | .sub | .mul | .extent _
  | .highIdx | .lowIdx | .read => 1
  | .joinIdx => 2
  | .rows | .cols | .mid | .parent | .tipIndex | .clip => 3
  | .pair u v => u.work + v.work + 2
  | .seq u v => u.work + v.work + 1
  | @tab _ _ _ _ _ _ _ _ n _ _ d u => d.work + loopCost n u.work
  | @sum _ _ _ _ _ _ _ n _ _ d u => d.work + loopCost n u.work
  | @pack _ _ _ _ _ _ _ _ n _ p => 1 + (2 + visits (fun i => (p i).work) (List.finRange n))

theorem run_eq {f : A → B} (p : Code F f) (x : A) :
    p.run x = ⟨f x, p.work⟩ := by
  induction p with
  | pair u v iu iv => simp only [run, iu, iv, work]
  | seq u v iu iv => simp only [run, iu, iv, work]
  | tab d u hd hu => simp only [run, hd, hu, tabulate_uniform, work]
  | sum d u hd hu => simp only [run, hd, hu, addUp_uniform, work]
  | pack p hp => simp only [run, hp, tabulate_eq, work]
  | _ => rfl

/-- Uniqueness, termination and the two observations of a single run. -/
theorem total_unique {f : A → B} (p : Code F f) (x : A) :
    ∃ z : Result B, p.run x = z ∧ z.value = f x ∧ z.cost = p.work ∧
      ∀ y, p.run x = y → y = z := by
  exact ⟨_, p.run_eq x, rfl, rfl, fun _ h => h.symm.trans (p.run_eq x)⟩

end Code
end FastLDMI.MM
