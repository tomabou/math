import GMP.Panels.Decoder.Eligible

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

open GMP.Cost GMP.Structures.Generation GMP.Reduction.ArrayCode

variable {E A : Type} {L M N : Registers} {I : Edges} {T : Graph (p+1) p}
  {P : Fragment p} {F : Forest P.D} {s : Store} {b₀ : Array Bool}


inductive Located (F : Forest P.D) (i : ℕ) : ℕ × ℕ → Prop where
  | none (no : ∀ j, j.val < i → ¬P.eligible F j) : Located F i (p,p)
  | only (x : Fin p) (ok : P.eligible F x) (pre : x.val < i)
      (unique : ∀ j, j.val < i → P.eligible F j → j=x) :
      Located F i (x.val,p)
  | many (x y : Fin p) (l : P.eligible F x) (r : P.eligible F y) (ne : x ≠ y) :
      Located F i (x.val,y.val)

theorem collect_spec (tree : Encodes b₀ P.tree) (R : Rep F s) (x : Fin p)
    {q : ℕ × ℕ} (old : Located F x.val q) :
    let z := collectAt x.val ((p,b₀,s.1),q)
    z.1.1 = (p,b₀,s.1) ∧ Located F (x.val+1) z.1.2 ∧ z.2 ≤ 20 := by
  obtain ⟨ok,tm⟩ := eligible_spec tree R x
  let run := eligibleAt ((p,b₀,s.1),x.val)
  have cost : run.2 ≤ 15 := tm
  change run.1 = true ↔ _ at ok
  simp only [collectAt,branch,Cost.lt,ret]
  by_cases yes : run.1 = true
  · have fit := ok.mp yes
    cases old with
    | none no =>
      have uniq : ∀ j : Fin p, j.val < x.val+1 → P.eligible F j → j=x := by
        intro j h e
        apply Fin.ext
        have : ¬j.val < x.val := fun k => no j k e
        omega
      simp only [show (eligibleAt ((p,b₀,s.1),x.val)).1 = true from yes,ite_true,
        lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨trivial,.only x fit (by omega) uniq,by omega⟩
    | only i pre lt _ =>
      simp only [show (eligibleAt ((p,b₀,s.1),x.val)).1 = true from yes,ite_true,
        i.isLt,decide_true,lt_self_iff_false,decide_false,Bool.false_eq_true,ite_false]
      exact ⟨trivial,.many i x pre fit (by omega),by omega⟩
    | many i j l r ne =>
      simp only [show (eligibleAt ((p,b₀,s.1),x.val)).1 = true from yes,ite_true,
        i.isLt,j.isLt,decide_true]
      exact ⟨trivial,.many i j l r ne,by omega⟩
  have off := mt ok.mpr yes
  simp only [show ¬(eligibleAt ((p,b₀,s.1),x.val)).1 = true from yes,Bool.false_eq_true,ite_false]
  refine ⟨trivial,?_,by omega⟩
  cases old with
  | none no =>
    exact .none fun j h => if pre : j.val < x.val then no j pre
      else (show x = j by omega) ▸ off
  | only i y pre uniq =>
    exact .only i y (by omega) fun j h ej =>
      uniq j (by by_contra bad; exact off ((show j = x by omega) ▸ ej)) ej
  | many i j l r ne => exact .many i j l r ne

end GMP.Panels.Decoder
