import FastLDMI.Blocking.Pipe.Scalar.Contacts
import FastLDMI.Audit.Closures.Packed

/-!
# Reading a masked table via the carried dimensions

The interval in each walk is implemented by two counters. The one tag
test and two field reads of `readNode 2` become one counter test, an
increment and a decrement. No index list is assumed to be in storage.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Sized
open FastLDMI.Audit.Closures Control
open MM (Result Mat)
variable {V W K : Type} {n k j : ℕ}

def up (f : Fin n → Result W) : (m i : ℕ) → i+m ≤ n → Result (List W)
  | 0,_,_ => ⟨[],test1+produce 1⟩
  | m+1,i,h =>
    let t := f ⟨i,by omega⟩
    let r := up f m (i+1) (by omega)
    ⟨t.value::r.value,test1+2*arith1+callWith 1+t.cost+callWith 2+r.cost+push1+produce 1⟩

theorem walk_map {U : Type} (f : V → Result W) (g : U → V) (l : List U) :
    walk f (l.map g) = walk (fun i => f (g i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons,walk,walk,ih]

theorem up_walk (f : Fin n → Result W) (m i : ℕ) (h : i+m ≤ n) :
    up f m i h = walk (fun j => f ⟨i+j.val,by omega⟩) (List.finRange m) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [up,List.finRange_succ,walk,walk_map,ih]
    have e : (fun j : Fin m => f ⟨i+1+j.val,by omega⟩) =
        (fun j : Fin m => f ⟨i+j.succ.val,by omega⟩) := by
      funext j
      exact congrArg f (Fin.ext (by simp only [Fin.val_succ];omega))
    rw [e]
    rfl

def interval (n : ℕ) (f : Fin n → Result W) := up f n 0 (Nat.zero_add n).le

theorem interval_ok (f : Fin n → Result W) :
    interval n f = walk f (List.finRange n) := by
  rw [interval,up_walk]
  have e : (fun j : Fin n => f ⟨0+j.val,by omega⟩) = f := by
    funext j
    exact congrArg f (Fin.ext (Nat.zero_add _))
  rw [e]

variable [Field K]

def column (r : Fin n → Port V) (c : Fin k → Query W) (A : Mat K n k) (v : Fin k) :=
  interval n fun u => Result.mk (if opens (r u) (c v) then A u v else 0)
    (8*fetch1+2*test1+arith1+test1+produce 1)

theorem column_ok (r : Fin n → Port V) (c : Fin k → Query W) (A : Mat K n k) :
    column r c A = localize r c A := by
  funext v
  rw [column,interval_ok]
  rfl

def showCells (a : Block (Port V)) (b : Block (Query W)) (A : Mat K n k)
    (u : a.1 = n) (v : b.1 = k) :=
  interval b.1 (column a.2 b.2 (fun i j => A (Fin.cast u i) (Fin.cast v j)))

theorem count (xs : List V) : (carry xs).value.1 = xs.length := by rw [carry_exact]

def read (rs : List (Port V)) (cs : List (Query W)) (A : Mat K rs.length cs.length) :=
  let r := carry rs
  let c := carry cs
  let q := showCells r.value c.value A (count rs) (count cs)
  Result.mk q.value (callWith 1+r.cost+callWith 1+c.cost+callWith 4+q.cost+produce 1)

theorem read_ok (rs : List (Port V)) (cs : List (Query W)) (A : Mat K rs.length cs.length) :
    read rs cs A = maskTile rs cs A := by
  have use (r : Result (Block (Port V))) (c : Result (Block (Query W)))
      (h : r.value.1 = rs.length) (w : c.value.1 = cs.length)
      (u : r = ⟨⟨rs.length,(pack rs).value⟩,(pack rs).cost⟩)
      (v : c = ⟨⟨cs.length,(pack cs).value⟩,(pack cs).cost⟩) :
      let q := showCells r.value c.value A h w
      Result.mk q.value (callWith 1+r.cost+callWith 1+c.cost+callWith 4+q.cost+produce 1) =
        maskTile rs cs A := by
    subst r c
    simp only [maskTile,showCells,interval_ok,column_ok]
    rfl
  exact use _ _ (count rs) (count cs) (carry_exact rs) (carry_exact cs)

end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Numeric.Sized
