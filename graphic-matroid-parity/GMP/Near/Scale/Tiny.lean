import GMP.Near.Tiny
import GMP.Near.Scale.Material

/-!
# The three tiny-list prices

The constants below depend on the fixed programs and the
uniform gate parameters only.
-/

namespace GMP.Near.Scale

open GMP.Near.Bins GMP.Near.Aggregate

variable {k n b c C A B F P : ℕ} {s : Source k} {p : Method k}
    {r : Aggregate.Axes} {N : Network} {z : Depot} {f : Bool}

theorem Parameters.opening (h : Parameters s b) (data : Formed p C s r N)
    (fileOK : Records (feed N.g r) (file z)) (parts : r.2.2 = b^20)
    (start : P ≤ A*(s.1.1+owners (file z)+Bins.length z)) (F : ℕ) :
    Aggregate.material s r N C F + P + 1 ≤
      (C*(1+(2*C+2))+F*(1+2*(2*C+2))+1 + A*(1+(2*C+2))+1)*batch s r b := by
  have t := h.material data fileOK parts F
  let L := batch s r b
  have recnt := rectangles h.positive s.1.1 s.1.2.1 s.2.2.size
  change _ ≤ rowsCost s b at recnt
  have pos : 1 ≤ L := by unfold L batch; omega
  have count := (length_charge h.positive _ _).trans (h.mass data fileOK)
  have rows : rowsCost s b ≤ L := Nat.le_add_left _ _
  have vertices : s.1.1 ≤ L := (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have len : s.1.1+owners (file z)+Bins.length z ≤ (1+(2*C+2))*L := by
    have := count.trans (Nat.mul_le_mul_left _ rows)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc A]
  exact Nat.add_le_add (Nat.add_le_add t (start.trans (Nat.mul_le_mul_left _ len))) pos

theorem tiny_initial (f : Bool) (k c C F : ℕ) (u : Tiny.Rates) :
    ∃ L, ∀ (s : Source k) (p : Method k) r N z K b,
    Parameters s b → 0 < s.1.1 → b^10000 ≤ Time.width s.1.1 →
    Formed p C s r N → Records (feed N.g r) (file z) → r.2.2 = b^20 → K ≤ c*b →
    Aggregate.material s r N C F + Tiny.openingCost u (Catalog.extent f s,K) (chip s.1.1) z + 1 ≤
      L * batch s r b := by
  obtain ⟨A,price⟩ := opening (Partition.smallFactor f k) c u
  refine ⟨C*(1+(2*C+2))+F*(1+2*(2*C+2))+1 + A*(1+(2*C+2))+1,?_⟩
  intro s p r N z K b h hn packed formed ok parts hk
  have size : Catalog.extent f s ≤ Partition.smallFactor f k*period s.1.1 b :=
    (congrArg (Partition.smallFactor f k * ·) h.stride).le
  exact h.opening formed ok parts (price _ _ _ _ hn h.positive packed size hk) _

theorem Parameters.state (h : Parameters s b) (data : Formed p C s r N)
    (fileOK : Records (feed N.g r) (file z)) (parts : r.2.2 = b^20)
    {U : Short.Menu} {d : Cuts} (ok : Short.Ordered U z d)
    (cuts : U.width ≤ c*b) (copies : U.copies ≤ c*b^17)
    (pick : B ≤ c*b) (gate : P+1 ≤ c*b) (r₀ : Rates) (t : Tiny.Rates)
    (shape : Tiny.Shape) (room : shape.2 ≤ c*b) :
    b*Catalog.statePrice r₀ z U d A B (Tiny.statePrice t shape z U P) P ≤
      (weight r₀ A c (t.masks*((c+1)^6+1))*(2*C+2))*rowsCost s b := by
  have sized : Sizes (z,d) b c U.copies := by
    refine ⟨h.positive,?_,ok.table.width.le.trans cuts,copies⟩
    rw [Bins.parts,fileOK.header]
    exact parts
  rw [Nat.mul_assoc]
  exact (tiny r₀ t shape ok sized pick gate room).trans
    (Nat.mul_le_mul_left _ (h.mass data fileOK))

end GMP.Near.Scale
