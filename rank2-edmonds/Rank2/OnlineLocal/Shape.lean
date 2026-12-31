import Rank2.OnlineLocal.Sparse

/-! The sparse set representation stores one copy of each address.
Branches with no live entries are suppressed, which later allows an
enumeration bound in terms of the active set alone. -/

set_option autoImplicit false
namespace Rank2.OnlineLocal.Sparse.Node
open Online Online.Address
variable {A I : Type}

@[simp] theorem read_nil (l : List ℕ) (i : ℕ) : (read l i (nil : Node A)).val = none := by
  induction l generalizing i with
  | nil => rfl
  | cons k l ih => simp only [read];split <;> simp [right,left,ih]

def elems : Node A → List A
  | nil => []
  | leaf i => [i]
  | fork l r => l.elems ++ r.elems

@[simp] theorem elems_join (l r : Node A) : (join l r).elems = l.elems ++ r.elems := by
  cases l <;> cases r <;> rfl

variable [Address I]
inductive Shape : ℕ → ℕ → Node I → Prop where
  | nil {h b} : Shape h b .nil
  | leaf {i : I} {b} (hi : key i = b) : Shape 0 b (.leaf i)
  | fork {h b} {l r : Node I} (hl : Shape h b l) (hr : Shape h (b+2^h) r)
      (live : l ≠ .nil ∨ r ≠ .nil) : Shape (h+1) b (.fork l r)

namespace Shape
variable {h b : ℕ} {t l r : Node I} {i j : I}

theorem node (hl : Shape h b l) (hr : Shape h (b+2^h) r) :
    Shape (h+1) b (join l r) := by
  by_cases hp : l = .nil ∧ r = .nil
  · rw [hp.1,hp.2];exact .nil
  have hd : l ≠ .nil ∨ r ≠ .nil := not_and_or.mp hp
  have he : join l r = Node.fork l r := by cases l <;> cases r <;> simp_all [join]
  rw [he]
  exact .fork hl hr hd

theorem lo (ht : Shape (h+1) b t) : Shape h b t.left := by
  cases ht with
  | nil => exact .nil
  | fork hl _ _ => exact hl

theorem hi (ht : Shape (h+1) b t) : Shape h (b+2^h) t.right := by
  cases ht with
  | nil => exact .nil
  | fork _ hr _ => exact hr

theorem interval (ht : Shape h b t) (hi : i ∈ t.elems) :
    b ≤ key i ∧ key i < b+2^h := by
  induction ht with
  | nil => simp [elems] at hi
  | leaf hk =>
    simp only [elems,List.mem_singleton] at hi
    simp [hi,hk]
  | fork hl hr _ ihl ihr =>
    rw [pow_succ]
    rcases List.mem_append.mp hi with h|h
    · have := ihl h;omega
    · have := ihr h;omega

theorem ordered (ht : Shape h b t) :
    t.elems.Pairwise (fun i j => key i < key j) := by
  induction ht with
  | nil => exact .nil
  | leaf _ => simp [elems]
  | fork hl hr _ ihl ihr =>
    exact List.pairwise_append.mpr
      ⟨ihl,ihr,fun _ hi _ hj => lt_of_lt_of_le (hl.interval hi).2 (hr.interval hj).1⟩

theorem nodup (ht : Shape h b t) : t.elems.Nodup :=
  ht.ordered.imp fun {_ _} h h' => (ne_of_lt h) (congrArg key h')

theorem inhabited (ht : Shape h b t) (hn : t ≠ .nil) : 0 < t.elems.length := by
  induction ht with
  | nil => contradiction
  | leaf _ => exact Nat.zero_lt_one
  | fork hl hr hp ihl ihr =>
    rw [elems,List.length_append]
    rcases hp with h|h
    · have := ihl h; omega
    · have := ihr h; omega

theorem edit_ok (ht : Shape h b t) (a : Bool)
    (hl : b ≤ key i) (hr : key i < b+2^h) :
    Shape h b (edit (if a then some i else none) (cuts h) (key i-b) t).val := by
  induction h generalizing b t with
  | zero =>
    simp only [pow_zero] at hr
    cases a
    · exact .nil
    · exact .leaf (by omega)
  | succ h ih =>
    rw [cuts,edit]
    rw [pow_succ] at hr
    split
    · exact node (ih ht.lo hl (by omega)) ht.hi
    · rw [Nat.sub_sub]
      exact node ht.lo (ih ht.hi (by omega) (by omega))

end Shape
end Rank2.OnlineLocal.Sparse.Node
