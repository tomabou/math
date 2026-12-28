import GMP.Execution.Table

/-!
# Following a sparse table across arbitrary clients

`History` is a transcript of the table calls only. It records the
answer to each read together with the exact primitive events of all
the calls, in order. The client can choose its next request using all
the answers so far. The transcript is proof data and adds no operation
to the language.

`realize` uses an arbitrary initial backing store. `bounded` shows that
bounded old contents and bounded writes stay bounded after any prefix.
`addresses` includes the reverse lookup made on a stale position.
-/

namespace GMP.Execution.Stale

open GMP.Cost GMP.Structures.Raw

inductive Call where
  | read (address answer : ℕ)
  | write (address value : ℕ)

inductive History {X : Type} (read : X → ℕ → Log ℕ) (write : X → ℕ → ℕ → Log X) :
    X → List Call → List Event → X → Prop where
  | stop (x : X) : History read write x [] [] x
  | lookup {x y cs es} (i : ℕ) (tail : History read write x cs es y) :
      History read write x (.read i (read x i).1 :: cs) ((read x i).2 ++ es) y
  | update {x y cs es} (i v : ℕ) (tail : History read write (write x i v).1 cs es y) :
      History read write x (.write i v :: cs) ((write x i v).2 ++ es) y

abbrev Logical := History (fun s i => Table.read (s,i)) (fun s i v => Table.write (s,i,v))
abbrev Physical := History (fun a : Backing => Table.get a.2) (fun a i v => Table.edit (a,i,v))

variable {s t : Sparse} {a b : Backing} {cs : List Call} {es : List Event} {n M : ℕ}
  {cells : Array ℕ}

theorem follow (steps : Logical s cs es t) (old : Sparse.Models s a) :
    ∃ b, Physical a cs es b ∧ Sparse.Models t b := by
  induction steps generalizing a with
  | stop => exact ⟨a,.stop _,old⟩
  | lookup i _ ih =>
    obtain ⟨b,rest,new⟩ := ih old
    refine ⟨b,?_,new⟩
    simpa only [Table.realizes_read old i] using History.lookup i rest
  | update i v _ ih =>
    obtain ⟨state,events⟩ := Table.realizes_write old i v
    obtain ⟨b,rest,new⟩ := ih state
    refine ⟨b,?_,new⟩
    simpa only [events] using History.update (x := a) i v rest

theorem realize (steps : Logical (Table.make n).1 cs es t) (space : cells.size = 3*n) :
    ∃ b, Physical (n,0,cells) cs es b ∧ Sparse.Models t b :=
  follow steps (Table.realizes_make n cells space)

/-- Words in the table stay bounded by the original maximum, the
capacity and the values written. This includes every inactive cell. -/
structure Box (M : ℕ) (a : Backing) : Prop where
  capacity : a.1 ≤ M
  valid : Valid a.1 a.2
  contents : ∀ j, cell a.2.2 j ≤ M

private theorem set_bound (h : ∀ j, cell cells j ≤ M) (i : ℕ)
    {v : ℕ} (hv : v ≤ M) : ∀ j, cell (cells.setIfInBounds i v) j ≤ M := by
  intro j
  simp only [cell,Array.getElem?_setIfInBounds]
  split
  · split
    · exact hv
    · exact Nat.zero_le _
  · exact h j

theorem Box.step (h : Box M a) (i v : ℕ) (hv : v ≤ M) :
    Box M (Table.edit (a,i,v)).1 := by
  rw [← erase_val (Table.edit _),Table.edit_eq]
  by_cases ok : i < a.1
  · simp only [Sparse.update,Cost.lt,Cost.branch,ok,decide_true,ite_true,Cost.frame,
      GMP.Structures.Raw.put_eq]
    refine ⟨h.capacity,h.valid.store_valid ok v,?_⟩
    have hs := (h.valid.slot_lt ok).le.trans h.capacity
    exact set_bound (set_bound (set_bound h.contents _ hs) _ hv) _ (ok.le.trans h.capacity)
  · simp only [Sparse.update,Cost.lt,Cost.branch,ok,decide_false,Bool.false_eq_true,
      ite_false,Cost.ret]
    exact h

theorem preserve (steps : Physical a cs es b) (old : Box M a)
    (values : ∀ i v, Call.write i v ∈ cs → v ≤ M) : Box M b := by
  induction steps with
  | stop => exact old
  | lookup _ _ ih => exact ih old (fun i v h => values i v (List.mem_cons_of_mem _ h))
  | update i v _ ih =>
    exact ih (old.step i v (values i v (List.mem_cons_self ..)))
      (fun j w h => values j w (List.mem_cons_of_mem _ h))

theorem bounded (steps : Physical (n,0,cells) cs es b)
    (space : cells.size = 3*n) (hn : n ≤ M) (old : ∀ j, cell cells j ≤ M)
    (values : ∀ i v, Call.write i v ∈ cs → v ≤ M) : Box M b :=
  preserve steps ⟨hn,start_valid space.ge,old⟩ values

/-- All intermediate address products are bounded by the displayed
offsets. No condition on `i` is needed for a read, even when `n=0`. -/
theorem addresses (h : Box M a) (i : ℕ) :
    let j := (Table.check a.2 i).1.1
    3 * i + 1 ≤ 3 * max i M + 2 ∧
    3 * j + 2 ≤ 3 * M + 2 ∧
    (Table.get a.2 i).1 ≤ M ∧
    (i < a.1 → 3 * i + 1 < 3 * a.1 ∧
        3 * slot a.2 i + 2 < 3 * a.1 ∧ GMP.Structures.Raw.next a.2 i ≤ M) := by
  have pos : (Table.check a.2 i).1.1 ≤ M := h.contents (3*i)
  have ans : (Table.get a.2 i).1 ≤ M := by
    rw [← erase_val (Table.get _ _),Table.get_eq,peek_eq]
    simp only [value]
    split
    · exact h.contents (3*i+1)
    · exact Nat.zero_le _
  refine ⟨by omega,by omega,ans,?_⟩
  intro hi
  have lim := h.valid.slot_lt hi
  exact ⟨by omega,by omega,(h.valid.next_le hi).trans h.capacity⟩

end GMP.Execution.Stale
