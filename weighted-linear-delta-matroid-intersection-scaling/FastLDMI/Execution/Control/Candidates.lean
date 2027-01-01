import FastLDMI.Execution.Control.Degrees

/-! A candidate filter needs only scalar terminal counts, edge counts, and a single size read for each vertex. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}
namespace Safe
variable {F : A → HeapTree t m} {U : A → Mask t} {V : A → Fin m}
  {p : Prog F} {q : Prog U} {w : Prog V} {x : A}

theorem small (u : Safe b p x) (s : m ≤ b) (h : 2 ≤ b) :
    Safe b p.small x := by
  apply u.verts.filter s
  intro i
  exact ((Safe.lift u).degree Safe.right s (by omega)).le (Safe.low h)
    ((degree_le _ _).trans s) h

theorem equal (u : Safe b p x) (a : Safe b q x) (s : m ≤ b) (r : t ≤ b) (h : 2 ≤ b) :
    Safe b (p.equal q) x := by
  apply (u.small s h).filter s
  intro i
  exact ((Safe.lift u).number (Safe.lift a) Safe.right s r (by omega)).natEq
    ((Safe.lift u).degree Safe.right s (by omega))
    ((number_le _ _ _).trans r) ((degree_le _ _).trans s)

theorem large (u : Safe b p x) (a : Safe b q x) (v : Safe b w x)
    (s : m ≤ b) (r : t ≤ b) (h : 2 ≤ b) :
    Safe b (Prog.lt (p.degree w) (p.number q w)) x :=
  (u.degree v s (by omega)).lt (u.number a v s r (by omega))
    ((degree_le _ _).trans s) ((number_le _ _ _).trans r)

theorem candidates {f : A → ℕ} {g : A → Fin m → ℕ} {j : A → Rule}
    {k : Prog f} {z : Prog g} {l : Prog j}
    (u : Safe b p x) (a : Safe b q x) (e : Safe b k x) (c : Safe b z x) (d : Safe b l x)
    (s : m ≤ b) (r : t ≤ b) (h : 2 ≤ b) (y : f x ≤ b) (sz : ∀ i, g x i ≤ b) :
    Safe b (p.candidates q k z l) x := by
  apply Safe.cast
  apply Safe.branch (d.ruleEq tag) (fun _ => u.verts)
  intro _
  apply Safe.branch (d.ruleEq tag)
  · exact fun _ => u.verts.filter s (fun _ => (Safe.lift u).large (Safe.lift a) Safe.right s r h)
  intro _
  apply Safe.branch (d.ruleEq tag)
  · exact fun _ => (u.equal a s r h).filter s (fun i =>
      ((Safe.lift c).read Safe.right s).le (Safe.lift e) (sz i) y)
  exact fun _ => (u.small s h).filter s (fun _ =>
    (Safe.lift u).large (Safe.lift a) Safe.right s r h)

end Safe
end FastLDMI.Steps.Arithmetic
