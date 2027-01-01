import FastLDMI.MM.Core
import LDMI.Scale
import FastLDMI.HI.Code.Main

/-! # The population field in the scalar search -/

open LDMI Finset
namespace FastLDMI.HI.Code.Slots
noncomputable section
variable {U : Type} [DecidableEq U]

/-- Explicit bit array with its population in one scalar slot. -/
structure Bits (U : Type) where
  bit : U → Bool
  population : ℕ

def pack (d : Axis U) (m : Finset U) : Bits U := ⟨d.encode m,m.card⟩

def empty (U : Type) : Bits U := ⟨fun _ => false,0⟩

def store (i : U) (b : Bool) (v : Bits U) : Bits U :=
  ⟨Function.update v.bit i b,v.population+b.toNat⟩

/-- One index, iteration test, advance and bit store. Two extra steps
for updating the scalar count from the output of the predicate program.
The blank output denotes unassigned space until the pass finishes.
No prior value of a bit is inspected. -/
def pass (p : U → MM.Result Bool) : List U → MM.Result (Bits U)
  | [] => ⟨empty U,1+4⟩
  | i::is =>
    let z := pass p is
    let v := p i
    ⟨store i v.value z.value,z.cost+v.cost+2+4⟩

theorem store_ok (i : U) (b : Bool) (d : Axis U) (m : Finset U) (h : i ∉ m) :
    store i b (pack d m) = pack d (if b then insert i m else m) := by
  unfold store pack
  congr 1
  · funext j
    by_cases e : j = i
    · subst j; cases b <;> simp [Axis.encode,h]
    cases b <;> simp [Axis.encode,e,Function.update_of_ne]
  cases b <;> simp [h]

theorem blank (d : Axis U) : empty U = pack d ∅ := by
  simp [empty,pack]
  funext i; simp [Axis.encode]

theorem pass_ok (d : Axis U) (p : U → MM.Result Bool)
    (l : List U) (h : l.Nodup) :
    pass p l =
      ⟨pack d ((l.filter (fun i => (p i).value)).toFinset),
        1+visit l (fun i => (p i).cost+2)⟩ := by
  induction l with
  | nil => simp [pass,blank d,visit]
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp h
    have k : i ∉ (l.filter (fun i => (p i).value)).toFinset := by simp [a]
    simp only [pass,ih b,store_ok i _ d _ k,visit,List.map_cons,List.sum_cons]
    congr 1
    · cases t : (p i).value <;> simp [t]
    omega

/-- The cost of `Run.mask` is exactly the cost of the joint scan,
including a cardinality readable in one instruction by `Atom.count`. -/
theorem mask_exact [Fintype U] (d : Axis U) (p : U → MM.Result Bool) :
    pass p d.indices =
      ⟨pack d (univ.filter (fun i => (p i).value)),
        1+visit d.indices (fun i => (p i).cost+2)⟩ := by
  rw [pass_ok d p _ d.nodup]
  congr 2
  ext i
  simp [d.contains]

/-- For an unsorted list of addresses, read the old bit to avoid
counting duplicates and increment only if the bit was false. -/
def change (i : U) (v : Bits U) : Bits U :=
  ⟨Function.update v.bit i true,v.population+(!v.bit i).toNat⟩

theorem change_ok (i : U) (d : Axis U) (m : Finset U) :
    change i (pack d m) = pack d (insert i m) := by
  unfold change pack
  congr 1
  · funext j
    by_cases e : j = i
    · subst j; simp [Axis.encode]
    simp [Axis.encode,e,Function.update_of_ne]
  by_cases a : i ∈ m <;> simp [Axis.encode,a]

/-- Five steps per cell pay for producing false, storing it, and
the three operations for indexing and advancing the loop. -/
def clear : List U → MM.Result (U → Bool)
  | [] => ⟨fun _ => false,4⟩
  | i::is =>
    let u := clear is
    ⟨Function.update u.value i false,u.cost+1+4⟩

theorem clear_ok (l : List U) :
    clear l = ⟨fun _ => false,visit (List.range l.length) (fun _ => 1)⟩ := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [clear,ih]
    simp only [visit_const,List.length_range,List.length_cons]
    congr 1
    · funext j; by_cases t : j = i <;> simp [t,Function.update_apply]
    omega

def mark (d : Axis U) : List U → MM.Result (Bits U)
  | [] =>
    let a := clear d.indices
    ⟨⟨a.value,0⟩,2+a.cost+4⟩
  | i::is =>
    let v := mark d is
    ⟨change i v.value,v.cost+4+4⟩

theorem mark_exact (d : Axis U) (l : List U) :
    mark d l = ⟨pack d l.toFinset,markTime d.len l⟩ := by
  induction l with
  | nil =>
    simp only [mark,clear_ok,List.toFinset_nil,markTime]
    rw [←blank d]
    rfl
  | cons i l ih =>
    rw [mark,ih]
    simp only [change_ok,List.toFinset_cons,markTime,visit_const,List.length_cons]
    congr 1
    omega

end
end FastLDMI.HI.Code.Slots
