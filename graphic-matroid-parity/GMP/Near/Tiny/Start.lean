import GMP.Near.Tiny.Initial

/-!
# All initial words in linear cost
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed GMP.Reduction.ArrayCode

abbrev InitialInput := Shape × Short.Library

def ownersFormula : Formula Bit (fun x : InitialInput => x.2.1.size) := by fixed_formula
def start := Short.produce 0 ownersFormula initialScan.run

theorem checkedStart : Checked Bit (fun x => keep x (start x)) :=
  Short.checkedProduce .index 0 ownersFormula initialScan.checked

def Started (d : Shape) (L : Short.Library) (a : Array ℕ) :=
  Short.Written a L.1.size (Initial d L)

theorem start_spec : ∃ C, ∀ (d : Shape) y z L, Short.Charted y z L d.1 →
    let r := start (d,L)
    Started d L r.1 ∧ r.2 ≤ C*(L.1.size+L.2.1.size+1) := by
  obtain ⟨H,b⟩ := initialScan.bound
  obtain ⟨P,p⟩ := Short.weighted_spec 0 ownersFormula initialScan.run
  refine ⟨P+7+H*5,?_⟩
  intro d y z L h
  let f := Bins.first z.1.2
  have mono (u) (hu : u < L.1.size) : f u ≤ f (u+1) :=
    h.stock.ready.le (hu.trans_eq h.size)
  have price (u) (hu : u < L.1.size) :
      Initial d L u (initialScan.run ((d,L),u)).1 ∧
        (initialScan.run ((d,L),u)).2 ≤ H*5*(f (u+1)-f u+1) := by
    rw [initialScan.value]
    refine ⟨initial_spec h (hu.trans_eq h.size), (b ((d,L),u)).trans ?_⟩
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have le : Short.extent L u ≤ f (u+1)-f u := h.span u hu
    simp only [width]
    omega
  obtain ⟨out,time⟩ := p (d,L) _ f (H*5) mono price
  have total : f L.1.size = L.2.1.size := by
    rw [h.size,h.len]
    exact h.stock.ready.top
  dsimp only at time
  rw [total] at time
  refine ⟨out,time.trans ?_⟩
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one]
  omega

end GMP.Near.Tiny
