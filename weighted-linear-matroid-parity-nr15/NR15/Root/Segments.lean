import NR15.Root.DfsPaid

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

open DNS.Spine DNS
variable {D E : Finset T} {u v w₀ : ↥T → F} {o : AllOrNone h T}
  {a₀ : ∀ i, h (h i) = h i}

abbrev Label (F : Type) := Stack × Bool × ℕ × Mem F
abbrev Inventory (F : Type) := ℕ × Mem (Label F)

def Spells (e : I → ℕ) : Section I F → Label F → Prop
  | .first S i c, z => Stack.Lists z.1 (S.image e) ∧
    z.2.1 = true ∧ z.2.2.1 = e i ∧ ∀ j ∈ S, z.2.2.2 (e j) = c j
  | .second S i, z => Stack.Lists z.1 (S.image e) ∧
    z.2.1 = false ∧ z.2.2.1 = e i

variable {e : I → ℕ} {z : Label F} {b : Section T F}

theorem Spells.lift (a : Spells (here T e) b z) : Spells e b.lift z := by
  cases b with
  | first D i c =>
    obtain ⟨l,r,y,n⟩ := a
    refine ⟨by rw [← image_cast]; exact l,r,y,?_⟩
    intro j m
    obtain ⟨k,t,rfl⟩ := mem_image.mp m
    rw [extend,dite_eq_left k.property]
    exact n _ t
  | second =>
    obtain ⟨l,r,y⟩ := a
    exact ⟨by rw [← image_cast]; exact l,r,y⟩

def Print (e : I → ℕ) (L : List (Section I F)) (A : Inventory F) :=
  A.1 = L.length ∧ ∀ k (h : k < L.length), Spells e L[k] (A.2 k)

theorem Print.lift {L : List (Section T F)} {A : Inventory F}
    (a : Print (here T e) L A) : Print e (L.map Section.lift) A := by
  refine ⟨by rw [List.length_map]; exact a.1,?_⟩
  intro k m
  rw [List.getElem_map]
  exact (a.2 k (by simpa using m)).lift

def PackedList (s : Stack) (l : List ℕ) :=
  s.1 = l.length ∧ ∀ k (m : k < l.length), s.2 k = l[k]

theorem packed_repr (l : List ℕ) :
    PackedList (NR15.Run.Flow.Stack.repr 0 l.reverse) l := by
  induction l using List.reverseRecOn
  case nil => simp [PackedList]
  case append_singleton l a ih =>
    simp only [List.reverse_append,List.reverse_singleton,List.cons_append,
      List.nil_append,NR15.Run.Flow.Stack.repr]
    refine ⟨by simp [NR15.Run.Flow.Stack.put],?_⟩
    intro k h
    by_cases m : k = l.length
    · subst k; simp [NR15.Run.Flow.Stack.put]
    have q : k < l.length := by simp at h; omega
    rw [List.getElem_append_left q]
    simpa [NR15.Run.Flow.Stack.put,store_other _ _ m] using ih.2 _ q

end NR15.Root.Flag
