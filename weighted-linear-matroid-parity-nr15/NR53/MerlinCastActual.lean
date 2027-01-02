import NR53.PetrelKeysIndex
import NR53.InitLabPeriodCasting

/-! Real leaves have the two endpoints of a named pair. For parity and signs only the exposed pairs need to be considered. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Mark
open Finset Ordinary Wedge Wedge.Recover Substitute.Pool Recovery.Extract
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {m n i j r : ℕ} {l v : Answer} {b : Mem Bool} {u : Mem ℕ}
  {e : ↥(chosen r l.2) → Fin n} {x : Fin n}
variable {S : Selection r} {a : Layout m S n} {d : Addr}
  {j₀ i₀ : Fin n} {k : Fin m} {root : Fin n → Fin n}
  {π : Fin n → ℤ} {U : Set (Fin n)}
open scoped Classical
open Phys.Reader Spin Spin.Deferred
variable {s : Fin n → ℤ} {c : Stock F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}

def Plain (a : Layout m S n) (U : Set (Fin n)) (π s : Fin n → ℤ) :=
  ∀ k, a.leg (k,false) ∉ U →
    s (a.leg (k,false)) = s (a.leg (k,true)) ∧
      (π (a.leg (k,false)) + π (a.leg (k,true))) % 2 = 0

theorem IsPair.out (q : IsPair a root U j₀ k)
    (d : ∀ i, i ∈ U ↔ root i ∈ U) : a.leg (k,false) ∉ U := by
  have h : a.leg (k,false) ∈ legs a k := in_legs.mpr ⟨_,rfl⟩
  rw [q.2.2] at h
  exact fun y => q.1 ((show root _ = j₀ from h) ▸ (d _).mp y)

theorem IsPair.actual (q : IsPair a root U j₀ k)
    (d : ∀ i, i ∈ U ↔ root i ∈ U) (g : Plain a U π s)
    (h : root i₀ = j₀) (o : i₀ ≠ j₀) :
    Refill.localName root j₀ i₀ ∧ s j₀ = s i₀ ∧ (π i₀ + π j₀) % 2 = 0 := by
  obtain ⟨r,l⟩ := g k (q.out d)
  have t : i₀ ∈ legs a k := by rw [q.2.2];exact h
  have y := q.here
  have j (i) (v : root i = j₀) : i ∈ legs a k := by rw [q.2.2];exact v
  refine ⟨⟨q.2.1,h,?_⟩,?_⟩
  · intro i v
    have z := j i v
    simp only [legs,Set.mem_insert_iff,Set.mem_singleton_iff] at z t y
    grind
  · simp only [legs,Set.mem_insert_iff,Set.mem_singleton_iff] at t y
    rcases t with t|t <;> rcases y with y|y
    · exact (o (t.trans y.symm)).elim
    · rw [t,y]
      exact ⟨r.symm,l⟩
    · rw [t,y,add_comm]
      exact ⟨r,l⟩
    exact (o (t.trans y.symm)).elim

/-! Record the shape and duration of each deferred part. The shape is used solely in the proof of the retained postorder. -/
structure Cuts (root : Fin n → Fin n) (U : Set (Fin n))
    (π s : Fin n → ℤ) (shape : Fin n → Spin.Structure (Fin n)) (span₀ : Fin n → ℕ) :
    Prop where
  closed : ∀ i, i ∈ U ↔ root i ∈ U
  shapeAt : ∀ i ∈ U, (shape i).zone = part root (root i) ∧ 0 < span₀ i
  side : ∀ j ∈ U, root j = j →
    (∃ i ∈ part root j, s i ≠ -1) ∧
    (∀ i ∈ part root j, ∀ k ∈ part root j, π i % 2 = π k % 2) ∧
    (∀ k ∈ part root j, ∃ i ∈ part root j, Spin.Deferred.edge j k s i ≠ -1)

def mixed (m : ℕ) (d : Addr) (u : Mem ℕ) (root : Fin n → Fin n)
    (shape : Fin n → Spin.Structure (Fin n)) (span₀ : Fin n → ℕ) : Casting n m :=
  ⟨root,atoms m n (route m n d u),shape,span₀⟩

end NR53.Branched.Rescan.Period.Mark
