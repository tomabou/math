import FastLDMI.Global.Concrete.Vector

/-!
# Forward vector copy and a length handle for an arbitrary caller

A header is produced by the copy loop, including on an empty list.
The input length occurs only in types and invariants of `store`. A
successful cell read is just a read of the filled array at that address.
-/

namespace FastLDMI.Pulse.Consecutive

variable {A B : Type}

/-- The proof fields used for reading the filled interval are erased.
Only the copy procedure pays for writing the interval and advancing
the counter. No second pass converts the table to a different type. -/
def store (l : List A) (old : ℕ → Option A) :
    MM.Result ((Fin l.length → A) × ℕ) :=
  let z := write l 0 old
  have h : ∀ i : Fin l.length, (z.value.cell i.val).isSome :=
    fun i => Option.isSome_of_eq_some ((exact l old).2.2 i)
  ⟨(fun i => (z.value.cell i.val).get (h i),z.value.next),z.cost⟩

theorem store_eq (l : List A) (old : ℕ → Option A) :
    store l old = ⟨((Pulse.vector l).val,l.length),(Pulse.vector l).time⟩ := by
  obtain ⟨c,h,g⟩ := exact l old
  simp only [store,MM.Result.mk.injEq,Prod.mk.injEq]
  exact ⟨⟨funext fun i => Option.get_of_eq_some _ (g i),h⟩,c⟩

/-- A procedure boundary at which the length is available throughout
the continuation. This includes callbacks that read it multiple times. -/
def continueWith (l : List A) (old : ℕ → Option A)
    (k : (Fin l.length → A) → ℕ → Pulse B) : MM.Result B :=
  let a := store l old
  let z := k a.value.1 a.value.2
  ⟨z.val,a.cost+1+z.time⟩

theorem continueWith_eq (l : List A) (old : ℕ → Option A)
    (k : (Fin l.length → A) → ℕ → Pulse B) :
    continueWith l old k =
      let z := Pulse.vector l >>= fun a => k a l.length
      ⟨z.val,z.time⟩ := by
  simp only [continueWith,store_eq,bind_val,bind_time]

theorem read_length (l : List A) (old : ℕ → Option A)
    (k : (Fin l.length → A) → ℕ → Pulse B) :
    let a := store l old
    let b := k a.value.1 a.value.2
    let c := Pulse.vector l >>= fun v => Pulse.ref l.length >>= k v
    c.val = b.val ∧ c.time = a.cost + 1 + (1 + 1 + b.time) := by
  simp only [store_eq,bind_val,bind_time,ref_val,ref_time]
  exact ⟨trivial,trivial⟩

end FastLDMI.Pulse.Consecutive
