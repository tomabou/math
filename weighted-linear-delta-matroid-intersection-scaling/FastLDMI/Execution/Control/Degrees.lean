import FastLDMI.Execution.Control.Filters

/-! Degrees and terminal counts are cardinalities of masks over individual edges and terminals. No structural assumptions on the supplied tree are needed. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Evaluation
variable {A B C : Type} {m n b a i j t u v : ℕ}
namespace Safe
variable {F : A → HeapTree t m} {U : A → Mask t} {V : A → Fin m}
  {p : Prog F} {q : Prog U} {w : Prog V} {x : A}

theorem verts (u : Safe b p x) : Safe b p.verts x := u.seq (atom (by simp [arguments]))
theorem edges (u : Safe b p x) : Safe b p.edges x := u.seq (atom (by simp [arguments]))
theorem src (u : Safe b p x) : Safe b p.src x := u.seq (atom (by simp [arguments]))
theorem dst (u : Safe b p x) : Safe b p.dst x := u.seq (atom (by simp [arguments]))
theorem shade (u : Safe b p x) : Safe b p.shade x := u.seq (atom (by simp [arguments]))
theorem pos (u : Safe b p x) : Safe b p.pos x := u.seq (atom (by simp [arguments]))

theorem incident (u : Safe b p x) (v : Safe b w x) (s : m ≤ b) :
    Safe b (p.incident w) x := by
  apply u.edges.filter s
  intro i
  exact Safe.either (((Safe.lift u).src.read Safe.right s).finEq (Safe.lift v) s)
    (((Safe.lift u).dst.read Safe.right s).finEq (Safe.lift v) s)

theorem degree (u : Safe b p x) (v : Safe b w x) (s : m ≤ b) (h : 0 < b) :
    Safe b (p.degree w) x := (u.incident v s).card s h

theorem number (u : Safe b p x) (a : Safe b q x) (v : Safe b w x)
    (s : m ≤ b) (r : t ≤ b) (h : 0 < b) :
    Safe b (p.number q w) x :=
  (a.filter r (fun _ => ((Safe.lift u.pos).read Safe.right r).finEq (Safe.lift v) s)).card r h

theorem count_le (s : Mask m) : s.card ≤ m :=
  (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)

theorem degree_le (z : HeapTree t m) (i : Fin m) : z.degree i ≤ m :=
  count_le _

theorem number_le (z : HeapTree t m) (s : Mask t) (i : Fin m) : z.number s i ≤ t :=
  count_le _

end Safe
end FastLDMI.Steps.Arithmetic
