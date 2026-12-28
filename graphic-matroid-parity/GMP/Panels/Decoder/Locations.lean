import GMP.Panels.Decoder.Located

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


theorem locate_spec (tree : Encodes b₀ P.tree) (R : Rep F s) :
    let z := locate (p,b₀,s.1)
    z.1.1 = (p,b₀,s.1) ∧ Located F p z.1.2 ∧ z.2 ≤ 1+p*22 := by
  let I := fun i (q : Locator × ℕ × ℕ) => q.1 = (p,b₀,s.1) ∧ Located F i q.2
  have init : I 0 ((p,b₀,s.1),p,p) := ⟨rfl,.none (by intros; omega)⟩
  have step (i) (h : i < p) (q : Locator × ℕ × ℕ) (old : I i q) :
      I (i+1) (collectAt i q).1 ∧ (collectAt i q).2 ≤ 20 := by
    rcases q with ⟨l,v⟩
    obtain ⟨rfl,ok⟩ := old
    obtain ⟨eq,yes,tm⟩ := collect_spec tree R ⟨i,h⟩ ok
    exact ⟨⟨eq,yes⟩,tm⟩
  obtain ⟨ok,tm⟩ := loop_bound I init step
  exact ⟨ok.1,ok.2,tm⟩

end GMP.Panels.Decoder

