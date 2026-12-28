import GMP.Reduction.Array.Scatter

/-!
# Counting sort as a charged program on scalar arrays

Each label is read during the histogram and again during stable
relocation. The intervening scan makes one pass over the digit universe.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {d : Digit} {xs : Array ℕ} {n m c : ℕ}

def pass (d : Digit) (xs : Array ℕ) (n : ℕ) : Run (Array ℕ) :=
  Cost.bind (histogram d xs n) fun counts =>
  Cost.bind (prefixScan n counts) fun start =>
  scatter d xs start

theorem pass_spec (h : Valid d xs n c) :
    (pass d xs n).1.toList = Buckets.all d xs.toList n ∧
    (pass d xs n).2 ≤ 15 + 11*n + xs.size*(2*c+26) := by
  obtain ⟨counts,p⟩ := histogram_spec h
  obtain ⟨start,q⟩ := prefix_spec counts
  obtain ⟨eq,r⟩ := scatter_spec h start
  refine ⟨eq,?_⟩
  simp only [pass,Cost.bind]
  rw [show 2*c+26 = (c+10)+(c+16) by omega,Nat.mul_add xs.size (c+10)]
  omega

theorem range_map (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- Semantic equality and a bound for one occurrence of an endpoint digit. -/
def Realizes (d : Digit) (g : Fin m → Fin n) (c : ℕ) : Prop :=
  ∀ p, (d p.val).1 = (g p).val ∧ (d p.val).2 ≤ c

variable {g : Fin m → Fin n} {ps : List (Fin m)}

theorem Realizes.valid (h : Realizes d g c) (hs : xs.toList = ps.map Fin.val) :
    Valid d xs n c := by
  intro i hi
  rw [hs] at hi
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hi
  exact ⟨by rw [(h p).1]; exact (g p).isLt,(h p).2⟩

theorem Realizes.list (h : Realizes d g c) (ps : List (Fin m)) :
    Buckets.all d (ps.map Fin.val) n = (Radix.pass g ps).val.map Fin.val := by
  rw [Buckets.all,← range_map,List.flatMap_map,Radix.pass_eq,List.map_flatMap]
  apply List.flatMap_congr
  intro i _
  simp only [Buckets.bucket,List.filter_map]
  congr 2
  funext p
  simp only [Function.comp_apply,(h p).1]
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

theorem Realizes.sort (h : Realizes d g c) (hs : xs.toList = ps.map Fin.val) :
    (pass d xs n).1.toList = (Radix.pass g ps).val.map Fin.val ∧
    (pass d xs n).2 ≤ 15 + 11*n + ps.length*(2*c+26) := by
  obtain ⟨eq,cost⟩ := pass_spec (h.valid hs)
  rw [hs,h.list] at eq
  rw [← Array.length_toList (xs := xs),hs,List.length_map] at cost
  exact ⟨eq,cost⟩

end GMP.Reduction.ArrayCode
