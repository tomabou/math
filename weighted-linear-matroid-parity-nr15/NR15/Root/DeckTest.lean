import NR15.Root.StackOrder
import NR15.Root.Boards

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Net
open NR15.DP
variable {f g x y z w : I → F} {L M : List (Gate I F)}
  {P V R Q : Finset ℕ} {A : Columns F}
  {D : ℕ → I → F} {a b c d : Col F} {r : F} {i j k : ℕ}

variable {u v : Token I F} {X Y : List (Token I F)} {E B : Deck I F}
    {η : ℕ → Finset I}


def Answer {I α : Type} (p : α → Prop) (B : Cards I α) : Option (Finset I) → Prop
  | none => Fail p B
  | some T => ∃ H w, Flagged p B H w ∧ w.2 = T

theorem Answer.left {α : Type} {p : α → Prop} {A B : Cards I α} {U : Finset I}
    (t : Answer p A (some U)) : Answer p (A++B) (some U) := by
  obtain ⟨H,w,⟨⟨E,x⟩,m,n⟩,q⟩ := t
  exact ⟨H,w,⟨⟨E++B,by rw [x,List.append_assoc,List.cons_append]⟩,m,n⟩,q⟩

theorem Answer.right {α : Type} {p : α → Prop} {A B : Cards I α} {U : Option (Finset I)}
    (f : Answer p A none) (t : Answer p B U) : Answer p (A++B) U := by
  cases U with
  | none =>
    intro v m
    exact (List.mem_append.mp m).elim (f v) (t v)
  | some T =>
    obtain ⟨H,w,⟨⟨E,x⟩,m,n⟩,q⟩ := t
    exact ⟨A++H,w,⟨⟨E,by rw [x,List.append_assoc]⟩,
      fun v h => (List.mem_append.mp h).elim (f v) (m v),n⟩,q⟩

def bundle (B : Deck I F) (u : Item I (Gate I F)) :=
  (B.map Prod.fst).map (join fold u)

variable {j₀ : Item I (Gate I F)} {d₀ : Stub I F}
variable (e : StackOK V A D η R B)
    (t : Links D R a j₀.1.1) (q : Links D R b j₀.1.2)
include e t q

theorem StackOK.pair (c : d₀ ∈ B) :
    Pair V A a b d₀.2 ↔ test (D 0) (D 1) (join fold j₀ d₀.1).1 := by
  rw [(e.run _ c).pair (t.restrict (e.bound _ c)) (q.restrict (e.bound _ c))]
  change _ ↔ det _ _ (fold d₀.1.1 j₀.1).1 (fold d₀.1.1 j₀.1).2 ≠ 0
  rw [fold_eq]

theorem StackOK.failed (p : ¬∃ P ⊆ R, Pair V A a b P) :
    Answer (test (D 0) (D 1)) (bundle B j₀) none := by
  intro w m s
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,m₀,rfl⟩ := List.mem_map.mp n
  exact p ⟨_,e.bound d m₀,(e.pair t q m₀).mpr s⟩

theorem StackOK.best (p : Best R (Pair V A a b) P) :
    Answer (test (D 0) (D 1)) (bundle B j₀) (some (support η P ∪ j₀.2)) := by
  obtain ⟨d,m,rfl⟩ := e.find _ p.sub _ _ _ _ p.ok (t.restrict p.sub) (q.restrict p.sub)
  obtain ⟨L,M,r⟩ := List.append_of_mem m
  refine ⟨bundle L j₀,join fold j₀ d.1,⟨⟨bundle M j₀,by simp [bundle,r]⟩,?_,
    (e.pair t q m).mp p.ok⟩,?_⟩
  · intro v n w
    obtain ⟨u,n₀,rfl⟩ := List.mem_map.mp n
    obtain ⟨z,n₁,rfl⟩ := List.mem_map.mp n₀
    have y : z ∈ B := r.symm ▸ List.mem_append_left _ n₁
    have s := e.order
    rw [r,descending,List.pairwise_append] at s
    exact s.2.2 z n₁ d List.mem_cons_self
      (p.top z.2 (e.bound _ y) ((e.pair t q y).mpr w))
  exact congrArg (· ∪ j₀.2) (e.tags _ m)

end Net
end NR15.Root.Flag
