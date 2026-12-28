import GMP.Panels.Thick.Digits
import GMP.Tour.History.Snapshot

/-! # Highest eligible tile, including coincident breakpoints -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels.Thick
open GMP.Near.Geo
open GMP.Panels (Bit)
variable {d R : ℕ} {f : ℕ → ℕ} {buf : Sparse}


def cover (d R L : ℕ) := Digits.space d R (L+1)

def pred (d R L : ℕ) (buf : Sparse) (x : ℕ) :=
  Digits.query true d R (L+1) 0 (x+1) buf

def addTile (p : Table) (d R L i : ℕ) (buf : Sparse) :=
  Digits.insert true d R (L+1) 0 (start p i) i buf

def Found (p : Table) (k x j : ℕ) :=
  j < p.size ∧ j ≤ k ∧ start p j ≤ x ∧
    ∀ i < k, start p i ≤ x → i ≤ j

structure Built (p : Table) (d R L k : ℕ) (buf : Sparse) : Prop where
  size : buf.size = cover d R L
  every : ∀ x < L, Found p k x (pred d R L buf x)

theorem bootstrap (h : Translates L f p) (d R : ℕ) :
    Built p d R L 0 (blank (cover d R L)) := by
  refine ⟨rfl,?_⟩
  intro x _
  rw [pred,Digits.empty]
  exact ⟨h.nonempty,le_rfl,h.origin.trans_le (Nat.zero_le _),
    fun i hi => (Nat.not_lt_zero _ hi).elim⟩

theorem Built.next (h : Translates L f p) (pos : 0 < R) (fits : L+1 ≤ R^d)
    (ok : Built p d R L i buf) (lt : i < p.size) :
    Built p d R L (i+1) (addTile p d R L i buf) := by
  refine ⟨by rw [addTile,Digits.insert_size,ok.size],?_⟩
  intro x hx
  have ix := Nat.lt_succ_of_lt (h.bound _ lt)
  have hh := ok.every x hx
  rw [pred,addTile,Digits.query_insert _ ok.size.ge pos (Nat.succ_pos _) ix
    (Nat.succ_pos _) (Nat.succ_lt_succ hx) fits]
  have old := hh.2.1
  by_cases take : start p i ≤ x
  · unfold pred at old
    rw [ite_eq_left ⟨rfl,Nat.lt_succ_iff.mpr take⟩,Digits.join,ite_eq_left rfl,max_eq_right old]
    exact ⟨lt,Nat.le_succ _,take,fun j hj _ => Nat.le_of_lt_succ hj⟩
  rw [ite_eq_right (by simp [take]),Digits.join_zero]
  refine ⟨hh.1,old.trans (Nat.le_succ _),hh.2.2.1,?_⟩
  intro j hj yes
  have ne : j ≠ i := by rintro rfl; contradiction
  exact hh.2.2.2 j (by omega) yes

theorem found (h : Translates L f p) (hx : x < L)
    (ok : Found p p.size x j) :
    target p j + (x-start p j) = f x := by
  apply (h.translate ok.1 ok.2.2.1 _).symm
  unfold limit
  split
  · next lt => exact lt_of_not_ge (fun le => (Nat.not_succ_le_self _) (ok.2.2.2 _ lt le))
  exact hx

end GMP.Tour.Quick
