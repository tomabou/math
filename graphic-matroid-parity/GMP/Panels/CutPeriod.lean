import GMP.Panels.CutUpdate

/-!
# The old stack and new prefix after raising a terminal

Only proper descendants with tip level strictly below the current
height can constrain a later choice. Their order breaks equal levels
by opening time, placing an ancestor before its descendants.
-/

namespace GMP.Panels.Cuts

abbrev Date := ℕ × ℕ

def before (F : Forest) (t : ℕ) (i : ℕ) := (F.node i).base < t
instance (F : Forest) (t i : ℕ) : Decidable (before F t i) := by unfold before; infer_instance

def past (F : Forest) (t : ℕ) (l : List ℕ) := l.filter fun i => decide (before F t i)
def future (F : Forest) (t : ℕ) (l : List ℕ) := l.filter fun i => !decide (before F t i)
def later (F : Forest) (t f : ℕ) (l : List ℕ) := past F f (future F t l)
def ancestors (F : Forest) (d : Date) (l : List ℕ) := (eligible F d.2 (past F d.1 l)).reverse

def Advance (F : Forest) (l : List ℕ) (d k : Date) : Prop :=
  d.1 ≤ k.1 ∧ Allows F (past F d.1 l) d.2 k.2

structure Ordered (F : Forest) (l : List ℕ) : Prop where
  proper : Proper F l
  sorted : l.Pairwise fun i j => (F.node i).base ≤ (F.node j).base
  nesting : l.Pairwise fun i j => ∀ x, Covers F i x → Covers F j x → Inside F j i

variable {F : Forest} {l r : List ℕ} {i x y t f : ℕ} {d k : Date}

theorem mem_past : i ∈ past F t l ↔ i ∈ l ∧ (F.node i).base < t := by
  rw [past,List.mem_filter,decide_eq_true_eq]
  rfl

theorem mem_future : i ∈ future F t l ↔ i ∈ l ∧ ¬ (F.node i).base < t := by
  rw [future,List.mem_filter]
  change _ ↔ i ∈ l ∧ ¬ before F t i
  by_cases h : before F t i <;> simp [h]

theorem mem_later :
    i ∈ later F t f l ↔ (i ∈ l ∧ ¬ (F.node i).base < t) ∧ (F.node i).base < f := by
  rw [later,mem_past,mem_future]

theorem mem_ancestors : i ∈ ancestors F d l ↔ i ∈ past F d.1 l ∧ Covers F i d.2 := by
  rw [ancestors,List.mem_reverse,mem_eligible]

theorem Ordered.split (ord : Ordered F l) (t : ℕ) :
    past F t l ++ future F t l = l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp ord.sorted
    have tail : Ordered F l := ⟨fun _ m => ord.proper _ (List.mem_cons_of_mem _ m),sorted,
      (List.pairwise_cons.mp ord.nesting).2⟩
    by_cases small : before F t i
    · simp only [past,future,List.filter_cons,small,decide_true,ite_true,Bool.not_true,
        Bool.false_eq_true,ite_false,List.cons_append]
      exact congrArg (List.cons i) (ih tail)
    · have big (j) (m : j ∈ i::l) : ¬ before F t j := by
        rcases List.mem_cons.mp m with rfl|h
        · exact small
        · exact fun e => small ((first j h).trans_lt e)
      have a : past F t (i::l) = [] := List.filter_eq_nil_iff.mpr
        (fun j m => by simp [big j m])
      have b : future F t (i::l) = i::l := List.filter_eq_self.mpr
        (fun j m => by simp [big j m])
      rw [a,b,List.nil_append]

theorem Ordered.earlier (ord : Ordered F l) (h : t ≤ f) :
    past F f l = past F t l ++ later F t f l := by
  have e : past F f (past F t l) = past F t l :=
    List.filter_eq_self.mpr (fun _ m => decide_eq_true (((mem_past.mp m).2).trans_le h))
  conv => lhs; arg 3; rw [← ord.split t]
  unfold past at *
  rw [List.filter_append,e]
  rfl

theorem Ordered.remaining (ord : Ordered F l) (h : t ≤ f) :
    future F t l = later F t f l ++ future F f l := by
  apply List.append_cancel_left (as := past F t l)
  rw [ord.split,← List.append_assoc,← ord.earlier h,ord.split]

theorem Ordered.chain (ord : Ordered F l) (d : Date) : Chain F (ancestors F d l) := by
  have sub : List.Sublist (eligible F d.2 (past F d.1 l)) l :=
    (List.filter_sublist).trans List.filter_sublist
  apply List.pairwise_reverse.mpr
  have p := ord.nesting.sublist sub
  apply p.imp_of_mem
  intro a b ha hb step
  exact step _ (mem_eligible.mp ha).2 (mem_eligible.mp hb).2

end GMP.Panels.Cuts
