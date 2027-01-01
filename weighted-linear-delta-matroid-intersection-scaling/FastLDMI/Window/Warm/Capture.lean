import FastLDMI.Window.Warm.Events

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open DTree Arms.Dag MM Blocking.Emit Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {κ : ℕ}
  {i j : V} {l w : List V} {n k m : ℕ} {q : V → ℤ} {c : ℤ}
  {s t : State V K} {D : Data V K} {M : Model D} {p : Keys V}
  {a b : Option V} {P R : Finset V} {e : Bank V K}
variable {Q : Agenda V} {d : Desk V K} {A B : ℕ}
variable {E : Data V K} {F : Roster V K} {r : V → V} {z : Trace V}
  {f : V → K} {g : V → ℕ} {T : V → Finset V}
variable [DecidableEq K] {C : Clerk V K} {u : Marks V}
variable {y y₁ : Notebook V K}
variable {L : List (Signed V)} {k₀ : V → ℕ}

def Captured (s : State V K) (u : Marks V) (k₀ : V → ℕ) (L : List (Signed V)) :=
  ∀ j, inr j ∉ L → u.point j ≤ s.last ∧ Roster.Cut s u.slot (k₀ j) (u.point j)

def Notebook.save (y : Notebook V K) (k₀ : V → ℕ) (i : V) :=
  let a := if k₀ i = 0 then 0 else y.state.last
  (⟨{y with marks := {y.marks with point := Function.update y.marks.point i a}},
    steps [.read,.read,.read,.read,.jump,.read,.read,.write,.read,.read,.read,.read,.write,
      .read,.read,.read,.write,.write,.read,.write,.read,.write,.write]⟩ :
       Result (Notebook V K))

theorem Captured.keep (x : Captured s u k₀ (inl i::L)) : Captured s u k₀ L :=
  fun _ e => x _ (by simpa)

theorem Entry.capture {x : Result (Notebook V K)}
    (e : Entry C z E M q c p κ A B P R i s t y x)
    (u : Queue z k₀ n (inl i::L)) (v : s.Valid M) (a : z.on i)
    (k : Captured s y.marks k₀ (inl i::L)) :
    Captured t x.value.marks k₀ L := by
  intro j b
  rw [e.cut]
  have w := k.keep j b
  exact ⟨w.1.trans e.progress.persists.last,
    e.segment.cut e.progress.persists v w.2 (u.older _ (by simpa) i List.mem_cons_self a) w.1⟩

namespace Front
variable (h : Front C z E M q c p κ n P R s y)
include h

theorem save (d : Queue z k₀ n (inr i::L)) (a : Captured s y.marks k₀ (inr i::L))
    (v : Kept C z E D s y.marks n) :
    let b := (y.save k₀ i).value
    Front C z E M q c p κ n P R s b ∧ Captured s b.marks k₀ L ∧ Kept C z E D s b.marks n := by
  refine ⟨⟨h.book,h.operating,h.clean,h.good,h.pending,h.stage⟩,?_,v⟩
  intro j k
  simp only [Notebook.save,h.operating.program.last]
  by_cases b : j = i
  · subst j
    rw [Function.update_self]
    by_cases o : k₀ i = 0
    · rw [if_pos o,o]
      refine ⟨Nat.zero_le _,?_⟩
      intro x z
      have y := h.stage.order none x s.known_none z z
      exact iff_of_false (not_le.mpr z) ((Nat.lt_of_lt_of_le Nat.zero_lt_one y).not_ge)
    rw [if_neg o]
    have t := d.cutoff _ List.mem_cons_self
    exact ⟨le_rfl,h.stage.gap h.clean.valid (by omega)⟩
  rw [Function.update_of_ne b]
  exact a j (by simp [b,k])

end Front

end
end FastLDMI.Gliding
