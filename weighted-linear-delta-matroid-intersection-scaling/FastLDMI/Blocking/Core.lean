import FastLDMI.Blocking.Leaf

/-!
Branch-dependent timing for one sparse-sweep operation. The static
size counts both branches, only the branch taken by the interpreter
contributes to elapsed time.
-/

namespace FastLDMI.Blocking.Sparse
open MM

inductive Core (K : Type) [Field K] [DecidableEq K] (n : ℕ) :
    {A B : Type} → (A → B) → Type 1 where
  | atom {A B} {f : A → B} : Leaf K n f → Core K n f
  | pair {A B C} {f : A → B} {g : A → C} :
      Core K n f → Core K n g → Core K n (fun x => (f x,g x))
  | seq {A B C} {f : A → B} {g : B → C} :
      Core K n f → Core K n g → Core K n (fun x => g (f x))
  | branch {A B} {f : A → Bool} {g h : A → B} :
      Core K n f → Core K n g → Core K n h →
      Core K n (fun x => if f x then g x else h x)
  | opt {A B C} {f : A → Option C} {g : A → B} {h : A × C → B} :
      Core K n f → Core K n g → Core K n h →
      Core K n (fun x => match f x with | none => g x | some y => h (x,y))
  | list {A B C} {f : A → List C} {g : A → B} {h : A × C × List C → B} :
      Core K n f → Core K n g → Core K n h →
      Core K n (fun x => match f x with | [] => g x | y::ys => h (x,y,ys))

namespace Core
variable {K : Type} [Field K] [DecidableEq K] {n : ℕ}

def size {A B} {f : A → B} (p : Core K n f) : ℕ :=
  match p with
  | .atom _ => 1
  | .pair u v | .seq u v => u.size + v.size + 1
  | .branch u v w | .opt u v w | .list u v w => u.size + v.size + w.size + 1

def run {A B} {f : A → B} (p : Core K n f) (x : A) : Result B :=
  match p with
  | .atom l => l.run x
  | .pair u v =>
    let a := u.run x
    let b := v.run x
    ⟨(a.value,b.value),a.cost+b.cost+2⟩
  | .seq u v =>
    let a := u.run x
    let b := v.run a.value
    ⟨b.value,a.cost+1+b.cost⟩
  | .branch u v w =>
    let a := u.run x
    let b := if a.value then v.run x else w.run x
    ⟨b.value,a.cost+1+b.cost⟩
  | .opt u v w =>
    let a := u.run x
    match a.value with
    | none =>
      let b := v.run x
      ⟨b.value,a.cost+2+b.cost⟩
    | some y =>
      let b := w.run (x,y)
      ⟨b.value,a.cost+2+1+2+b.cost⟩
  | .list u v w =>
    let a := u.run x
    match a.value with
    | [] =>
      let b := v.run x
      ⟨b.value,a.cost+2+b.cost⟩
    | y::ys =>
      let b := w.run (x,y,ys)
      ⟨b.value,a.cost+2+2+4+b.cost⟩

def fee (n : ℕ) := price n + 8

theorem spec {A B} {f : A → B} (p : Core K n f) (x : A) :
    (p.run x).value = f x ∧ (p.run x).cost ≤ p.size * fee n := by
  have lower : 8 ≤ fee n := Nat.le_add_left _ _
  induction p with
  | atom l =>
    have a := l.spec x
    simp only [run,size,one_mul,fee]
    exact ⟨a.1,by omega⟩
  | pair u v iu iv =>
    obtain ⟨a,b⟩ := iu x
    obtain ⟨c,d⟩ := iv x
    simp only [run,size,a,c,add_mul,one_mul]
    exact ⟨trivial,by omega⟩
  | @seq A B C f g u v iu iv =>
    obtain ⟨a,b⟩ := iu x
    obtain ⟨c,d⟩ := iv (f x)
    simp only [run,size,a,add_mul,one_mul]
    exact ⟨c,by omega⟩
  | @branch A B f g h u v w iu iv iw =>
    obtain ⟨a,b⟩ := iu x
    obtain ⟨c,d⟩ := iv x
    obtain ⟨e,l⟩ := iw x
    simp only [run,size,a,add_mul,one_mul]
    split
    · exact ⟨c,by omega⟩
    exact ⟨e,by omega⟩
  | @opt A B C f g h u v w iu iv iw =>
    obtain ⟨a,b⟩ := iu x
    simp only [run,size,a,add_mul,one_mul]
    cases f x with
    | none =>
      obtain ⟨c,d⟩ := iv x
      exact ⟨c,by simp only []; omega⟩
    | some y =>
      obtain ⟨c,d⟩ := iw (x,y)
      exact ⟨c,by simp only []; omega⟩
  | @list A B C f g h u v w iu iv iw =>
    obtain ⟨a,b⟩ := iu x
    simp only [run,size,a,add_mul,one_mul]
    cases f x with
    | nil =>
      obtain ⟨c,d⟩ := iv x
      exact ⟨c,by simp only []; omega⟩
    | cons y ys =>
      obtain ⟨c,d⟩ := iw (x,y,ys)
      exact ⟨c,by simp only []; omega⟩

end Core
end FastLDMI.Blocking.Sparse
