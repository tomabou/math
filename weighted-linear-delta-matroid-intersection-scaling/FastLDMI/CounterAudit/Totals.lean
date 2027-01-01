import FastLDMI.CounterAudit.Slots
import FastLDMI.Window.Ruler.Minimum

/-! Magnitudes of weights and dual prices are summed before choosing a scalar cap. -/

namespace FastLDMI.CounterAudit
open LDMI Steps
open MM (Result)
open scoped Matrix

noncomputable section
variable {V U W R T I K A B : Type}

open Gliding

def digit (a : I → ℤ) (p : I → Scaling.Mark) (i : I) : Evaluation ℤ :=
  let w := a i
  let z := (p i).z
  ⟨4*(w-z),[.load,.load,.fetch,.load,.load,.fetch,.load,.arithmetic,
    .literal,.arithmetic,.store,.jump]⟩

theorem digit_ok (a : I → ℤ) (p : I → Scaling.Mark) (i : I) :
    (digit a p i).Emits (Ruler.digit a p i).value (Ruler.digit a p i).cost := ⟨rfl,rfl⟩

def dual (f : T → ℤ) (i : T) : Evaluation ℤ :=
  ⟨f i,[.load,.load,.fetch,.store]⟩

theorem dual_ok (f : T → ℤ) (i : T) :
    (dual f i).Emits (Ruler.fee f i).value (Ruler.fee f i).cost := ⟨rfl,rfl⟩

def total (f : V → Evaluation ℤ) : List V → Evaluation ℕ
  | [] => ⟨0,[.tag,.branch,.literal,.store]⟩
  | i::l =>
    let x := f i
    let y := total f l
    let z := magnitude x.value
    ⟨z.value+y.value,[.tag,.branch,.load,.load,.load,.jump] ++ x.events ++
      [.store,.jump] ++ y.events ++ z.events ++ [.load,.load,.arithmetic,.store,.store,.jump]⟩

theorem total_ok {f : V → Evaluation ℤ} {g : V → Result ℤ}
    (h : ∀ i, (f i).Emits (g i).value (g i).cost) (l : List V) :
    (total f l).Emits (Ruler.accumulate g l).value (Ruler.accumulate g l).cost := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons i l ih =>
    rw [total,Ruler.accumulate]
    constructor
    · dsimp only
      rw [(magnitude_ok _).1,(h i).1,ih.1]
    simp only [List.length_append,List.length_cons,List.length_nil,
      (h i).2,ih.2,(magnitude_ok _).2]
    change _ = (g i).cost+(Ruler.accumulate g l).cost+20
    omega

theorem total_bound (f : V → Evaluation ℤ) (l : List V) (m : ℕ)
    (h : ∀ i ∈ l, (f i).value.natAbs ≤ m) : (total f l).value ≤ l.length*m := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [total]
    dsimp only
    rw [(magnitude_ok _).1,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun j a => h j (List.mem_cons_of_mem i a))
      (h i (List.mem_cons_self ..))

/-- Two scalar additions, including the final successor. -/
def scale (i : Axis I) (t : Axis T) (a : I → ℤ) (p : I → Scaling.Mark) (f : T → ℤ) : Result ℕ :=
  let u := total (digit a p) i.indices
  let v := total (dual f) t.indices
  let sum : Evaluation ℕ :=
    ⟨u.value+v.value+1,[.load,.load,.arithmetic,.literal,.arithmetic,.store]⟩
  ⟨sum.value,u.events.length+v.events.length+(14+sum.events.length)⟩

theorem scale_ok (i : Axis I) (t : Axis T) (a : I → ℤ) (p : I → Scaling.Mark) (f : T → ℤ) :
    scale i t a p f = Ruler.scale i t a p f := by
  obtain ⟨u,u'⟩ := total_ok (digit_ok a p) i.indices
  obtain ⟨v,v'⟩ := total_ok (dual_ok f) t.indices
  simp only [scale,u,u',v,v']
  rfl

variable [DecidableEq W]

def cap (w : Axis W) (i : Axis I) (t : Axis T) (F : Finset W) (q : W → Option ℕ)
    (a : I → ℤ) (p : I → Scaling.Mark) (f : T → ℤ) : Result ℕ :=
  let k := Ruler.minimum F q w.indices
  let b := scale i t a p f
  ⟨k.value.getD b.value,k.cost+b.cost+20⟩

theorem cap_ok (w : Axis W) (i : Axis I) (t : Axis T) (F : Finset W) (q : W → Option ℕ)
    (a : I → ℤ) (p : I → Scaling.Mark) (f : T → ℤ) :
    cap w i t F q a p f = Ruler.cap w i t F q a p f := by
  rw [cap,scale_ok]
  rfl

end
end FastLDMI.CounterAudit
