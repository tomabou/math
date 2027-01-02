import NR53.BundleLapPath

/-! Cache correctness for physical representatives, including updates to the inspected side only. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Bundle
open NR53.Reserve.Splice
open Front Panel Scope OrderTree
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m i j k : ℕ}
variable {x : I → X} {B : I → Data F} {N K J ℓ : I → ℕ}
  {V : I → Plate F} {D : I → Ids} {Q : I → Index} {Y : I → Stick F}
variable {S : I → Strip F}
open NR53.Front.Look
variable {E : I → Keys} {R : I → Reserve.Dir} {A : I → Mem ℕ} {P : I → ℕ}
variable {U : I → Tablet F}
variable {L : I → Union.Links} {A₀ : I → Bool}
variable {a : Data F} {p p' : Tablet F} {q : Index} {t : ℕ}
  {d₀ d₁ : Ids} {D' : I → Ids} {U' : I → Tablet F} {L₀ : I → ℕ}
variable {r : Tablet F} {bit : Bool} {W : I → Tablet F}
variable {z : Agenda} {u : Inbox} {s : Sides} {g : OrderTree.Log.Book}
variable {h : Splice.Settings F} {f f' : LineUp F} {ℓ₀ : ℕ} {τ : ℝ}
variable {M : I → Splice.Settings F} {E₁ E₂ : I → LineUp F} {R₁ R₂ : I → ℕ}
variable {f'' : LineUp F} {l c e m₀ : ℕ} {L₁ : I → ℕ}
variable {j₁ i₁ t₁ : X → ℕ} {p₁ : X → Pane F}
variable {D₀ : I → ShiftSource F}
variable {Y₀ Y₁ : Mem Bool} {o : Office F} {g₀ : Bins} {d : Ids} {u₀ u₁ : Agenda}
variable {C : I → Reserve.Config F} {Z : I → Pause F} {b₀ : X → Mem ℕ} {g₁ : X → OrderTree.Log.Book}
variable {ρ₀ ρ₁ : Bool} {k' t' : ℕ} {y₀ y₁ : LineUp F}
variable {b : Directory} {B₀ : I → Directory} {E₃ : I → LineUp F} {s' : Sides}

def Indexed (s : Sides) := ∀ v, Exact (sideAt s v)

theorem indexed_empty : Indexed emptySides := by
  intro v
  cases v <;> exact blank_exact

theorem Indexed.put (a : Indexed s) (v : Bool) (d : Shelf) (g : Exact d) :
    Indexed (putSide s v d) := by
  intro u
  by_cases e : u = v
  · subst u
    rw [side_here]
    exact g
  rw [side_there _ _ _ _ e]
  exact a u

theorem Indexed.next (x : Indexed s) (v : Bool) (q : Mem Bool) :
    Indexed (putSide s v (gather q blank (sideAt s v).1)) :=
  x.put _ _ (gather_spec _ blank_exact _).1

theorem Indexed.hop (r : Hop a h f f' i j) (x : Indexed f.2.2.2) : Indexed f'.2.2.2 := by
  cases r with
  | ring | drop => exact x
  | @accept p d t _ _ _ =>
    let z := Splice.entryAt a h f p d
    exact x.next (across h.1.2 (keyOf f)) (dormant z h.1.2.2.2.2)

theorem Step.indexed (r : Step a b h f f' t j) (x : Indexed f.2.2.2) :
    Indexed f'.2.2.2 := by
  obtain ⟨_,_,_,_,m,_,rfl,_⟩ := r
  have e := Indexed.hop m x
  exact e

theorem Route.indexed (r : Route a b h p f f' l t j) (x : Indexed f.2.2.2) :
    Indexed f'.2.2.2 := by
  induction r with
  | stop => exact x
  | take u _ ih => exact ih (u.indexed x)

/-! Append the nonempty child hubs on both sides. The position where reading resumes is unchanged. -/
section
variable {ptr : Head.Pointers} {u₀' : Shelf} {q₁ : Index}

def occupies (q : Index) (i : ℕ) := decide (0 < (q i).1.1)

def enroll (b : Directory) (s : Sides) (d : Ids) : Sides :=
  (gather (occupies b.1) s.1 d,gather (occupies b.2) s.2 d)

theorem enroll_at (b : Directory) (s : Sides) (d : Ids) (v : Bool) :
    sideAt (enroll b s d) v = gather (occupies (choose b v)) (sideAt s v) d := by
  cases v <;> rfl

theorem Indexed.enroll (z : Indexed s) (b : Directory) (d : Ids) :
    Indexed (Bundle.enroll b s d) := by
  intro v
  rw [enroll_at]
  exact (gather_spec _ (z v) _).1

theorem enroll_hit (z : Indexed s) (b : Directory) (d : Ids) (v : Bool) (i : ℕ) :
    hit (sideAt (enroll b s d) v) i ↔ hit (sideAt s v) i ∨
      occurs d i ∧ 0 < (choose b v i).1.1 := by
  rw [enroll_at,(gather_spec _ (z v) _).2.2,occupies,decide_eq_true_eq]

theorem enroll_at_most (z : Indexed s) (b : Directory) (d : Ids) :
    (enroll b s d).1.1.1 ≤ s.1.1.1 + d.1 ∧ (enroll b s d).2.1.1 ≤ s.2.1.1 + d.1 :=
  ⟨(gather_spec (occupies b.1) (show Exact s.1 from z true) d).2.1,
    (gather_spec (occupies b.2) (show Exact s.2 from z false) d).2.1⟩

theorem enroll_size (z : Indexed s) (b : Directory) (d : Ids) :
    sideLen (enroll b s d) ≤ sideLen s + 2*d.1 := by
  obtain ⟨u,v⟩ := enroll_at_most z b d
  unfold sideLen
  omega

theorem enroll_credit (z : Indexed s) (b : Directory) (d : Ids) (p : Head.Pointers) :
    Head.credit (enroll b s d) p ≤ Head.credit s p + 2*d.1 := by
  obtain ⟨u,v⟩ := enroll_at_most z b d
  unfold Head.credit
  omega

end

end NR53.Reserve.Bundle
