import FastLDMI.Execution.Ordinal

/-! # Loop implementations with a counter and a remaining length

Arguments of type `ℕ` in the two procedures are scalar index words. A
body is given the current word. The equations below hold for every
interpretation of those words as the elements of the supplied tagged
range. The procedures do not inspect, materialize or update a list. -/

open LDMI
namespace FastLDMI.Cursor
open MM (Result)
variable {I J A B : Type} {n i : ℕ}

def forward (f : A → ℕ → Pulse A) : ℕ → ℕ → A → Result A
  | _,0,x => ⟨x,1+1+1⟩
  | i,n+1,x =>
    let y := f x i
    let z := forward f (i+1) n y.val
    ⟨z.value,1+1+1+1+1+1+y.time+1+z.cost⟩

def fold (f : ℕ → Pulse A) (x : B) (g : A → B → Pulse B) : ℕ → ℕ → Result B
  | _,0 => ⟨x,1+1+1⟩
  | i,n+1 =>
    let y := f i
    let z := fold f x g (i+1) n
    let u := g y.val z.value
    ⟨u.val,1+1+1+1+y.time+1+z.cost+1+u.time⟩

variable {a : Axis I} {l : List I}

theorem run_forward (g : A → I → Pulse A) (f : A → ℕ → Pulse A)
    (code : ∀ y j, f y (number a j) = g y j)
    (h : l.map (number a) = List.range' i n) (x : A) :
    forward f i n x = ⟨(Pulse.walk g x l).val,(Pulse.walk g x l).time⟩ := by
  induction l generalizing i n x with
  | nil => cases n with
    | zero => rfl
    | succ n => simp [List.range'] at h
  | cons j l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.map_cons,List.range'] at h
      obtain ⟨rfl,r⟩ := List.cons.inj h
      rw [forward]
      simp only [code,ih r,Pulse.walk,Pulse.bind_val,Pulse.ref_val,Pulse.bind_time,Pulse.ref_time]
      simp only [Result.mk.injEq]
      exact ⟨trivial,by omega⟩

theorem run_fold (p : I → Pulse A) (f : ℕ → Pulse A)
    (code : ∀ j, f (number a j) = p j)
    (h : l.map (number a) = List.range' i n) (x : B) (g : A → B → Pulse B) :
    fold f x g i n = ⟨(Pulse.roll l p x g).val,(Pulse.roll l p x g).time⟩ := by
  induction l generalizing i n with
  | nil => cases n with
    | zero => rfl
    | succ n => simp [List.range'] at h
  | cons j l ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      rw [List.map_cons,List.range'] at h
      obtain ⟨rfl,r⟩ := List.cons.inj h
      simp only [fold,code,ih r,Pulse.roll]

theorem walk_exact (g : A → I → Pulse A) (f : A → ℕ → Pulse A)
    (code : ∀ y j, f y (number a j) = g y j) (x : A) :
    forward f 0 (width a) x =
    ⟨(Pulse.walk g x a.indices).val,(Pulse.walk g x a.indices).time⟩ :=
  run_forward g f code (counter a) x

theorem roll_exact (p : I → Pulse A) (f : ℕ → Pulse A)
    (code : ∀ j, f (number a j) = p j) (x : B) (g : A → B → Pulse B) :
    fold f x g 0 (width a) =
    ⟨(Pulse.roll a.indices p x g).val,(Pulse.roll a.indices p x g).time⟩ :=
  run_fold p f code (counter a) x g

end FastLDMI.Cursor
