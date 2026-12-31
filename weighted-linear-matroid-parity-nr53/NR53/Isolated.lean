import NR53.Squeeze
import NR53.CompressRound

/-! Physical private pairs. Each consists of a required column, zero
on the private rows, and its dedicated coordinate vector. In the
matrix of required columns the column labels double as row labels. -/
set_option autoImplicit false
noncomputable section
namespace NR53
section
open Finset Matrix
variable {F : Type} [Field F] {r p h m e : ℕ}

def tailSet (m h : ℕ) := Extra.encode (∅ : Selection m) (univ : Selection h)

@[simp] theorem tail_mem (m : ℕ) (j : Fin h) :
    Fin.natAdd m j ∈ tailSet m h := (Extra.mem_last _ _ _).mpr (mem_univ _)
@[simp] theorem front_skip (h : ℕ) (j : Fin m) :
    Fin.castAdd h j ∉ tailSet m h := fun z =>
      notMem_empty _ ((Extra.mem_first _ _ _).mp z)

@[simp] theorem tail_card (m h : ℕ) : (tailSet m h).card = h := by
  rw [tailSet,Extra.count,card_univ,Fintype.card_fin,card_empty,zero_add]

theorem tail_iff {i : Fin (m+h)} :
    i ∈ tailSet m h ↔ ∃ j : Fin h, Fin.natAdd m j = i := by
  constructor
  · intro t
    obtain ⟨a,rfl⟩ := (finSumFinEquiv (m := m) (n := h)).surjective i
    rcases a with a|a
    · exact (front_skip h a t).elim
    · exact ⟨a,rfl⟩
  · rintro ⟨j,rfl⟩; exact tail_mem _ _

structure Neat (A : Mat F (r+h+h) (p+h)) : Prop extends Private A where
  blank : ∀ (j : Fin h) i, A (Fin.natAdd (r+h) j) (i,false) = 0

namespace Neat
variable {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e} {w : Fin p → ℤ}

def required (A : Mat F (r+h+h) (p+h)) :
    Matrix (Fin (r+h+h)) (Fin (r+h+h)) F :=
  Matrix.of fun x => Fin.addCases (fun _ => 0)
    (fun j => A x (Fin.natAdd p j,false))

@[simp] theorem required_last (A : Mat F (r+h+h) (p+h)) (x) (j : Fin h) :
    required A x (Fin.natAdd (r+h) j) = A x (Fin.natAdd p j,false) := by
  simp [required]

theorem bipartite (a : Neat A) : Bipartite (required A) (tailSet (r+h) h) := by
  intro x z nz
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m := r+h) (n := h)).surjective z
  rcases i with i|i
  · change required A x (Fin.castAdd h i) ≠ 0 at nz
    simp [required] at nz
  · refine ⟨?_,tail_mem _ i⟩
    intro hx
    obtain ⟨k,rfl⟩ := tail_iff.mp hx
    change required A _ (Fin.natAdd _ i) ≠ 0 at nz
    rw [required_last,a.blank] at nz
    contradiction

theorem value (a : Neat A) (j : Fin h) (x : Fin (r+h+h)) :
    A x (Fin.natAdd p j,true) = if x = Fin.natAdd (r+h) j then 1 else 0 := by
  have eq := congrFun (a.last j) x
  simpa [Matrix.col,Pi.single_apply] using eq

theorem required_minor (a : Neat A) (j : Fin h) (x : Fin (r+h+h)) :
    minor2 A (Fin.natAdd p j) x (Fin.natAdd (r+h) j) = A x (Fin.natAdd p j,false) := by
  rw [minor2,a.blank,a.value j (Fin.natAdd _ j)]
  simp

theorem oriented (a : Neat A) (j : Fin h) (x y : Fin (r+h+h))
    (nz : minor2 A (Fin.natAdd p j) x y ≠ 0) :
    (y = Fin.natAdd (r+h) j ∧ A x (Fin.natAdd p j,false) ≠ 0) ∨
    (x = Fin.natAdd (r+h) j ∧ A y (Fin.natAdd p j,false) ≠ 0) := by
  rw [minor2,a.value,a.value] at nz
  by_cases hx : x = Fin.natAdd (r+h) j <;>
    by_cases hy : y = Fin.natAdd (r+h) j <;> simp_all [a.blank]

theorem located (a : Neat A) (h : Weak A (Extra.pay h w) D) :
    D.located (required A) := by
  intro z x nz
  have t := (a.bipartite _ _ nz).2
  obtain ⟨j,rfl⟩ := tail_iff.mp t
  change required A x _ ≠ 0 at nz
  rw [required_last] at nz
  have q := h.localBound (Fin.natAdd _ j) x (Fin.natAdd _ j)
    (by rwa [a.required_minor])
  rwa [Extra.pay_last] at q

end Neat

end

/-! Each isolated equal pair is in every full-rank choice.
This verifies the premise used for the compression ratio. -/
section
open Matrix Finset CrossInverse
variable {F : Type} [Field F] {r p h m e : ℕ}

theorem CrossInverse.isolated {E B : Matrix (Fin m) (Fin m) F} {x z : Fin m}
    (b : CrossInverse E B) (nz : E x z ≠ 0)
    (row : ∀ y, E y z ≠ 0 → y = x) (col : ∀ y, E x y ≠ 0 → y = z) :
    B z x ≠ 0 := by
  intro zero
  apply nz
  rw [← b.cover,Matrix.mul_apply,sum_eq_single_of_mem x (mem_univ _)]
  · rw [Matrix.mul_apply,sum_eq_single_of_mem z (mem_univ _)]
    · rw [zero,mul_zero,zero_mul]
    · intro j _ ne
      by_cases q : E x j = 0
      · rw [q,zero_mul]
      · exact (ne (col _ q)).elim
  · intro i _ ne
    by_cases q : E i z = 0
    · rw [q,mul_zero]
    · exact (ne (row _ q)).elim

theorem Prices.located.forced {D : Prices m e} {P : Selection m}
    {K B : Matrix (Fin m) (Fin m) F} (a : D.located K)
    (b : CrossInverse (D.face K) B) (s : Bipartite K P) {x z : Fin m}
    (nz : K x z ≠ 0) (eq : D.price x + D.price z = 0) (same : D.same x z)
    (iso : ∀ y, D.same x y → y = x ∨ y = z) : x ∉ retained B ∧ z ∉ retained B := by
  obtain ⟨hx,hz⟩ := s _ _ nz
  have nz' : D.face K x z ≠ 0 := by simp [Prices.face,eq,nz]
  have co (u v) (e : D.face K u v ≠ 0) : D.same u v := by
    apply Prices.zero_dist_same
    rw [(a.equal e).2.1,D.dist_self]
  have l : B z x ≠ 0 := by
    apply b.isolated nz'
    · intro y ey
      have t := iso y (fun i hi => (same i hi).trans (co _ _ ey i hi).symm)
      exact t.resolve_right (fun u => (s _ _ (a.equal ey).2.2).1 (u.symm ▸ hz))
    · intro y ey
      exact (iso y (co _ _ ey)).resolve_left (fun u => hx (u ▸ (s _ _ (a.equal ey).2.2).2))
  exact ⟨fun m => (mem_sdiff.mp m).2 (mem_union_right _ (mem.mpr ⟨z,l⟩)),
    fun m => (mem_sdiff.mp m).2 (mem_union_left _ (mem.mpr ⟨x,l⟩))⟩

namespace Neat
variable {A : Mat F (r+h+h) (p+h)} {D : Prices (r+h+h) e} {w : Fin p → ℤ}
  {B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F}

theorem swept (a : Neat A) (weak : Weak A (Extra.pay h w) D)
    (b : CrossInverse (D.face (required A)) B) :
    Cleared.Swept A (Extra.pay h w) D (tailSet p h) (retained B) := by
  intro i hi x y nz s eq iso
  obtain ⟨j,rfl⟩ := tail_iff.mp hi
  rw [Extra.pay_last] at eq
  rcases a.oriented _ _ _ nz with ⟨rfl,t⟩|⟨rfl,t⟩
  · exact (a.located weak).forced b a.bipartite (by rwa [required_last]) eq s iso
  · apply And.symm
    apply (a.located weak).forced b a.bipartite (by rwa [required_last])
      (by omega) (fun l hl => (s l hl).symm)
    intro z hz
    exact (iso _ (fun l hl => (s l hl).trans (hz l hl))).symm

end Neat

end

end NR53
