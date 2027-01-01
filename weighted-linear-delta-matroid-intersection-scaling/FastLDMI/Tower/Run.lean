import FastLDMI.Stash.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Tower
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
variable {X Y Z : List (Stash.Trace V)} {e : Stash.Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable  {G : Finset V}
variable {I : Finset V}
variable {J : Finset V} {F : V → List (Stash.Trace V)} {ρ : List (Event V K)}


def silence (D : Finset V) : List (Stash.Trace V) → ℕ
  | [] => 0
  | e::r => mute D e.scope + silence D r

def Suits (M a : ℕ) (X : List (Stash.Trace V)) :=
  (∀ e ∈ X, M < e.scope.card ∧ e.scope.card ≤ a) ∧
    List.Pairwise (fun r s => s.scope ⊆ r.scope) X

omit [Fintype V] [DecidableEq V] in
theorem Suits.cons (b : Suits M a (e::X)) : Suits M a X :=
  ⟨fun _ h => b.1 _ (List.mem_cons_of_mem _ h),(List.pairwise_cons.mp b.2).2⟩

omit [Fintype V] [DecidableEq V] in
theorem Suits.tail (b : Suits M a X) : Suits M a X.tail := by
  cases X with
  | nil => exact b
  | cons => exact b.cons

omit [Fintype V] in
theorem quiet (D : Finset V) (X : List (Stash.Trace V))
    (d : ∀ e ∈ X, ¬(e.scope ∩ D).Nonempty) : silence D X = X.length := by
  induction X with
  | nil => rfl
  | cons e X ih =>
    rw [silence,mute,if_neg (d _ (List.mem_cons_self ..)),ih
      (fun _ h => d _ (List.mem_cons_of_mem _ h)),add_comm,List.length_cons]

omit [Fintype V] in
theorem marked (D : Finset V) (t : Suits M a X) :
    ∃ Y Z, X = Y ++ Z ∧ Stash.Ready D M a Y ∧ silence D X = Z.length := by
  induction X with
  | nil => exact ⟨[],[],rfl,by simp [Stash.Ready],rfl⟩
  | cons e X ih =>
    by_cases u : (e.scope ∩ D).Nonempty
    · obtain ⟨Y,Z,g,b,l⟩ := ih t.cons
      refine ⟨e::Y,Z,by rw [g]; rfl,?_,by rw [silence,mute,if_pos u,zero_add,l]⟩
      intro o p
      rcases List.mem_cons.mp p with rfl|p
      · obtain ⟨d,h⟩ := t.1 _ (List.mem_cons_self ..)
        exact ⟨d,h,u⟩
      exact b _ p
    refine ⟨[],e::X,rfl,by simp [Stash.Ready],quiet D _ ?_⟩
    intro y b z
    rcases List.mem_cons.mp b with rfl|b
    · exact u z
    exact u (z.mono (inter_subset_inter ((List.pairwise_cons.mp t.2).1 _ b) (Subset.refl _)))

omit [Fintype V] [DecidableEq V] in
theorem tail_heat (X : List (Stash.Trace V)) (p : ℤ) :
    ∃ p', heat X p ≤ 1+heat X.tail p' := by
  cases X with
  | nil => exact ⟨p,Nat.zero_le _⟩
  | cons o X =>
    refine ⟨p+o.len,?_⟩
    rw [heat,List.tail_cons]; unfold Parcel.bill;split <;> omega

omit [Fintype V] in
theorem last_heat (X Y : List (Stash.Trace V)) (p : ℤ) :
    heat (X++Y) p ≤ heat X p + Y.length := by
  induction X generalizing p with
  | nil => simpa [heat] using heat_le Y p
  | cons e X ih =>
    rw [List.cons_append,heat,heat,add_assoc]
    exact Nat.add_le_add le_rfl (ih _)


end
end FastLDMI.Tower
