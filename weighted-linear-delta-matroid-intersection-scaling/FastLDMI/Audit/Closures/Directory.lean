import FastLDMI.Audit.Closures.Roots
import FastLDMI.Blocking.DirectoryRun

/-! The two flat roots on an empty input, two actual tree traversals
on a read and three on an insertion. The extensional expansion is
used only for observing the outcome. -/
namespace FastLDMI.Blocking.Emit.Dir.Traces
open LDMI MM Sparse Sparse.Path
variable {V U E K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {m d : ℕ} (e : V ≃ Fin d)

abbrev Array2 (d m : ℕ) (U : Type) := Root d (Root (m+1) (Option U))

def seeSlots (a : Array2 d m U) : Table V U := fun z =>
  if h : z.2 < m+1 then (a.data (e z.1)).data ⟨z.2,h⟩ else none

omit [DecidableEq V] in
theorem valid (a : Array2 d m U) : Fits m (seeSlots e a) := by
  intro i j h
  exact dif_neg (show ¬j < m+1 by omega)

def access (a : Array2 d m U) (i : V) (k : ℕ) : Result (Option U) :=
  if h : k < m+1 then
    let x := Path.read a (e i)
    let y := Path.read x.value ⟨k,h⟩
    ⟨y.value,1+1+1+3+(1+2+x.cost)+2+y.cost⟩
  else ⟨none,1+1+1+1⟩

omit [DecidableEq V] in
theorem access_ok (a : Array2 d m U) (i : V) (k : ℕ) :
    access e a i k = Dir.get e m (seeSlots e a) i k := by
  have t : (access e a i k).value = (Dir.get e m (seeSlots e a) i k).value := by
    rw [get_value e (valid e a)]
    by_cases h : k < m+1 <;>
      simp only [access,seeSlots,h,dif_pos,dif_neg,not_false_eq_true,read_ok,lookup]
  have w : (access e a i k).cost = (Dir.get e m (seeSlots e a) i k).cost := by
    by_cases h : k < m+1 <;>
      simp only [access,Dir.get,h,dif_pos,dif_neg,not_false_eq_true,peek,lookup,read_cost]
  exact congrArg₂ Result.mk t w

def update (a : Array2 d m U) (i : V) (k : ℕ) (x : U) : Result (Array2 d m U) :=
  if h : k < m+1 then
    let b := Path.read a (e i)
    let r := Path.store b.value ⟨k,h⟩ (some x)
    let z := Path.store a (e i) r.value
    ⟨z.value,1+1+1+3+(1+2+b.cost)+2+3+r.cost+4+(1+3+z.cost+1)⟩
  else ⟨a,1+1+1+1⟩

theorem update_value (a : Array2 d m U) (i : V) (k : ℕ) (x : U) :
    seeSlots e (update e a i k x).value = (Dir.put e m (seeSlots e a) i k x).value := by
  by_cases h : k < m+1
  · rw [put_value e (valid e a) (Nat.le_of_lt_succ h)]
    funext ⟨j,l⟩
    by_cases t : i = j
    · subst j
      by_cases r : l = k
      · subst l
        simp [seeSlots,update,h,store_cell,read_ok,lookup]
      simp [seeSlots,update,h,store_cell,read_ok,lookup,r,Fin.ext_iff]
    simp [seeSlots,update,h,store_cell,Ne.symm t]
  simp only [update,Dir.put,dif_neg h]

omit [DecidableEq V] in
theorem update_cost (a : Array2 d m U) (i : V) (k : ℕ) (x : U) :
    (update e a i k x).cost = (Dir.put e m (seeSlots e a) i k x).cost := by
  by_cases h : k < m+1 <;>
    simp only [update,Dir.put,h,dif_pos,dif_neg,not_false_eq_true,
      peek,mark,lookup,edit,read_cost,store_cost]

end FastLDMI.Blocking.Emit.Dir.Traces
