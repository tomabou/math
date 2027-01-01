import FastLDMI.Reef.Size

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Reef
open Arms Dag TJ TJ.Cull Wave
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}

variable {s z : State I} {y : Bool} {v : Reply I K}

variable [DecidableEq K]
open Dag.Scalar

variable {E : Type} {l t : List E} {d : E → Column I K} {f : E → Bool}
    {r : Note I K} {w u : List (E × Note I K)} {e : E}
    {m a a' : ℕ} {s' z' : State I}


/-- Order is read left to right. Both definitions use the exact prefix,
and remain meaningful when different tokens happen to hold equal data. -/
def Hush (a : E → K) (l : List E) := ∀ x ∈ l, a x = 0

def First (a : E → K) (x : E) (l : List E) :=
  ∃ r s, l = r ++ x :: s ∧ Hush a r ∧ a x ≠ 0

def Useful {D : Type} (g : D → Prop) (a : D → E → K) (l : List E) :=
  ∀ r x s, l = r ++ x :: s → ∃ z, g z ∧ Hush (a z) r ∧ a z x ≠ 0

variable {g : E → K}
omit [DecidableEq K]

@[simp] theorem hush_nil : Hush g [] := by simp [Hush]

@[simp] theorem hush_cons : Hush g (e::l) ↔ g e = 0 ∧ Hush g l := by simp [Hush]

@[simp] theorem hush_append : Hush g (l++t) ↔ Hush g l ∧ Hush g t :=
  by simp only [Hush,List.forall_mem_append]

omit [Field K] in
theorem split {X : Type} {r s u v : List X} {x : X} (h : r ++ s = u ++ x :: v) :
    (∃ w, r = u ++ x :: w ∧ v = w ++ s) ∨
      (∃ w, u = r ++ w ∧ s = w ++ x :: v) := by
  rcases List.append_eq_append_iff.mp h with ⟨w,y,z⟩|⟨w,y,z⟩
  · exact .inr ⟨_,y,z⟩
  cases w with
  | nil => exact .inr ⟨[],by simpa [y],by simpa using z.symm⟩
  | cons a w =>
    obtain ⟨rfl,k⟩ := List.cons.inj z
    exact .inl ⟨_,y,k⟩

theorem First.mem (m : First g e l) : e ∈ l := by
  obtain ⟨_,_,h,_⟩ := m;rw [h];simp

theorem First.ne (m : First g e l) : g e ≠ 0 := by
  obtain ⟨_,_,_,_,h⟩ := m;exact h

theorem First.append : First g e (l++t) ↔ First g e l ∨ Hush g l ∧ First g e t := by
  constructor
  · rintro ⟨r,s,k,u,v⟩
    rcases split k with ⟨w,e,_⟩|⟨w,rfl,e⟩
    · exact .inl ⟨_,_,e,u,v⟩
    exact .inr ⟨(hush_append.mp u).1,_,_,e,(hush_append.mp u).2,v⟩
  rintro (⟨r,s,rfl,d,a⟩|⟨u,r,s,rfl,d,a⟩)
  · exact ⟨r,s++t,by simp,d,a⟩
  exact ⟨l++r,s,by simp,hush_append.mpr ⟨u,d⟩,a⟩


end
end FastLDMI.Reef
