import Rank2.Internal.Read

/-! A square base matrix and a bounded number of outstanding width-two
corrections. The entries for one new correction use only the pivot
columns and rows of the represented matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

abbrev West (m : ℕ) := Mat (Ax m) (Fin 2)
abbrev North (m : ℕ) := Mat (Fin 2) (Ax m)
abbrev Frame (m : ℕ) := Both (West m) (North m)
abbrev Ledger (m k : ℕ) := Both (Face m) (Table (Fin k) (Frame m))

structure Book (m k : ℕ) (K : Type) where
  base : Surface m K
  L : Fin k → Matrix (Ax m) (Fin 2) K
  R : Fin k → Matrix (Fin 2) (Ax m) K

namespace Book
open Surface

variable {m k : ℕ} {K : Type} [Field K] {g : Gauge K} {h h' : ℕ}
    {D : Book m k K} {r : Fin m} {x : K}

def pack (D : Book m k K) : Ledger m k K := (D.base,fun i => (D.L i,D.R i))

def flat (D : Book m k K) : Surface m K := D.base + ∑ i, D.L i * D.R i

def blank (M : Surface m K) (k : ℕ) : Book m k K := ⟨M,fun _ => 0,fun _ => 0⟩
def empty (D : Book m k K) (i : Fin k) : Prop := D.L i = 0 ∧ D.R i = 0

def record (D : Book m k K) (i : Fin k) (r : Fin m) (x : K) : Book m k K :=
  let M := D.flat
  ⟨D.base, Function.update D.L i (M.west r * Site.little (M.pivot r) x),
    Function.update D.R i (M.north r)⟩

def factors (M : Surface m K) (r : Fin m) (x : K) : Frame m K :=
  (M.west r * Site.little (M.pivot r) x, M.north r)

theorem pack_record (D : Book m k K) (i : Fin k) (r : Fin m) (x : K) :
    (D.record i r x).pack =
      (D.base,Function.update D.pack.2 i (factors D.flat r x)) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases he : j = i <;> simp [record,pack,factors,he]

theorem blank_flat (M : Surface m K) (k : ℕ) : (blank M k).flat = M := by
  simp [flat,blank]

theorem blank_empty (M : Surface m K) (i : Fin k) : (blank M k).empty i := ⟨rfl,rfl⟩

theorem empty.record {i j : Fin k} (h : D.empty j) (hne : j ≠ i) :
    (D.record i r x).empty j := by
  simpa only [empty,Book.record,Function.update_of_ne hne] using h

theorem flat_record {i : Fin k} (hi : D.empty i) (r : Fin m) (x : K) :
    (D.record i r x).flat = D.flat.update r x := by
  let E := D.flat.west r * Site.little (D.flat.pivot r) x * D.flat.north r
  have he (j : Fin k) : (D.record i r x).L j * (D.record i r x).R j =
      D.L j * D.R j + if j = i then E else 0 := by
    by_cases hj : j = i
    · subst j; simp [record,E,hi.1]
    · simp [record,hj]
  conv_lhs => rw [flat]; simp only [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _),← add_assoc]
  rfl

theorem flat_cell (D : Book m k K) (i j : Ax m) :
    D.flat i j = D.base i j + ∑ p : Line k, D.L p.1 i p.2 * D.R p.1 p.2 j := by
  simp only [flat,Matrix.add_apply,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

def flattenL (D : Book m k K) : Matrix (Ax m) (Line k) K :=
  Matrix.of fun i p => D.L p.1 i p.2
def flattenR (D : Book m k K) : Matrix (Line k) (Ax m) K :=
  Matrix.of fun p j => D.R p.1 p.2 j

theorem flat_mul (D : Book m k K) :
    D.base + D.flattenL * D.flattenR = D.flat := by
  ext i j
  rw [flat_cell]; rfl

theorem low_blank {M : Surface m K} (hM : Small g h M)
    (h2 : 2 ≤ h) (k : ℕ) : Low g h (Ledger m k) (blank M k).pack := by
  have hz : height g 0 ≤ h :=
    (Fits.zero (b := 0) (d := 1) g one_ne_zero (ValidScale.one _)).height_le.trans h2
  exact ⟨hM,fun _ => ⟨fun _ _ => hz,fun _ _ => hz⟩⟩

theorem low_record {i : Fin k} (hd : Low g h (Ledger m k) D.pack)
    (hf : Low g h (Frame m) (factors D.flat r x)) :
    Low g h (Ledger m k) (D.record i r x).pack := by
  rw [pack_record]
  refine ⟨hd.1,?_⟩
  intro j
  change Low g h (Frame m) (Function.update D.pack.2 i (factors D.flat r x) j)
  by_cases he : j = i
  · rw [he,Function.update_self]; exact hf
  · rw [Function.update_of_ne he]; exact hd.2 j

end Book
end Rank2.Internal
