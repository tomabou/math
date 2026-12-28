import GMP.Near.Tiny.Open

/-!
# Initialization cost, including the first reserve of potential
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode

variable {E : Type} {k : ℕ} {y : Bins.Feed} {z : Bins.Depot} {d : Shape} {x : Kit}
    {S T : Bins.Snapshot E} {v : Tape}

theorem Stored.charge_le (h : Stored k y z d x) (C : ℕ) (v : Tape) :
    charge d x C v ≤ C * (2 * Bins.length z) :=
  bank_le h.index.choose_spec.chart C _

theorem Stable.later (h : Stable d x S v) (change : Bins.Changes S T) :
    Stable d x T v := ⟨h.1,h.2.later change⟩

private theorem price {a b c A B C s p q : ℕ} (d : Shape) (z : Bins.Depot)
    (u : a ≤ A*work d p) (v : b ≤ B*Short.costSize s d.1 q z)
    (w : c ≤ C*(Bins.owners (Bins.file z)+Bins.length z+1)) :
    a+(b+0+1)+1+c+1 ≤ (A+B+C+3)*budget d s p q z := by
  let M := budget d s p q z
  have hu := u.trans (Nat.mul_le_mul_left A (show work d p ≤ M by unfold M budget; omega))
  have hv := v.trans (Nat.mul_le_mul_left B
    (show Short.costSize s d.1 q z ≤ M by unfold M budget; omega))
  have hw := w.trans (Nat.mul_le_mul_left C
    (show _ ≤ M by unfold M budget Short.costSize; omega))
  have pos : 0 < M := Nat.succ_pos _
  change _ ≤ _*M
  simp only [Nat.add_mul]
  omega

def seed (s : ℕ) (d : Shape) (g : Graph) (z : Bins.Depot) : SeedData :=
  (d,(s,d.1),g,z)

theorem setup_spec (k : ℕ) : ∃ C p q, ∀ s d y z, Bins.Stock z →
    Bins.Records y (Bins.file z) → (∃ h, Layout y.1.1 y.1.2.size h d.1) →
    y.2.1 ≤ 2^(s*k) →
    let r := setup k (seed s d y.1.1 z)
    Stored k y z d r.1.1 ∧ (∀ {E : Type} (S : Bins.Snapshot E), Stable d r.1.1 S r.1) ∧
      r.2 ≤ C*budget d s p q z := by
  obtain ⟨A,p,make⟩ := generate_spec
  obtain ⟨B,q,build⟩ := Short.buildIndex_spec k
  obtain ⟨C,init⟩ := start_spec
  refine ⟨A+B+C+3,p,q,?_⟩
  intro s d y z stock records layout fit
  obtain ⟨table,u⟩ := make d
  obtain ⟨index,v⟩ := build s d.1 y z stock records layout fit
  obtain ⟨words,w⟩ := init d y z _ index.chart
  rw [index.chart.size,index.chart.len] at w
  simp only [setup,seed,Fixed.stage,first,base,Fixed.both,Cost.bind,keep,ret]
  exact ⟨⟨table,⟨s,index⟩⟩,fun {_} S => ⟨rfl,words.valid S index.chart⟩,price d z u v w⟩

end GMP.Near.Tiny
