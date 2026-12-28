import GMP.Hinge.Slot

/-!
# Physical reading of a four-terminal row
-/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Names GMP.Refresh
open GMP.Search.Ordered.Input
open GMP.Panels (FrozenChart)
open UMP.HI Finset Matrix

variable {n m k i j : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
    {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
    {h : FrozenChart G s t k a} {u v : Node n m}
    {rank rank' rot rot' : ℕ → ℕ} {C E : SignalSpace n m}

variable (B : h.Bag) {B' : h.Bag}

open GMP.Panels (atom)
variable {x y : B.Sprig} {w : Four.Support B.Sprig}

variable {q : Four.Quad ℕ}

theorem branch_entry (z : B.Sprig) :
    B.current *ᵥ atom z.val = fun x => B.current x z.val := by
  funext t
  simp [mulVec,dotProduct,atom]

theorem branch_tree (z : B.Sprig) (x : Node n m) (nz : atom z.val x ≠ 0) :
    B.basisFlag x = true := by
  by_cases e : z.val = x
  · exact e ▸ z.property
  simp [atom,e] at nz

namespace RowQuad

variable {B : h.Bag} (ok : B.RowQuad C q)
include ok

theorem touch (day : Tour.Realizes G B.activeAt rot rank)
    (l : ∀ x, E x ≠ 0 → B.basisFlag x = true) :
    q.Touch (voice rank E) ↔ C ⬝ᵥ B.current *ᵥ E ≠ 0 := by
  obtain ⟨L,R,a,b,rfl,_⟩ := ok.slots
  rw [Four.Quad.touch,add_dotProduct]
  change (¬ (Four.Path _ q.a q.b ↔ Four.Path _ q.c q.d)) ↔ _
  rw [a.path day l,b.path day l]
  exact (show ∀ a b : Bit, (¬(a ≠ 0 ↔ b ≠ 0)) ↔ a+b ≠ 0 by decide) _ _

theorem reads (day : Tour.Realizes G B.activeAt rot rank) (z : B.Sprig) :
    q.Touch ((B.grove day).side z) ↔ C ⬝ᵥ (fun x => B.current x z.val) ≠ 0 := by
  rw [B.branch_signal day z,ok.touch day (B.branch_tree z),B.branch_entry]

theorem pair_of (day : Tour.Realizes G B.activeAt rot rank)
    (nt : ¬ ∃ j, q.start j = q.stop j) :
    ∃ x y : Node n m, x ≠ y ∧ C = atom x + atom y ∧
      ∀ E : SignalSpace n m, (∀ x, E x ≠ 0 → B.basisFlag x = true) →
        (q.hit false (voice rank E) ↔ (B.current *ᵥ E) x ≠ 0) ∧
        (q.hit true (voice rank E) ↔ (B.current *ᵥ E) y ≠ 0) := by
  obtain ⟨L,R,a,b,rfl,ne⟩ := ok.slots
  obtain ⟨x,hx,bx,rfl,p,r⟩ := a.occupied (fun e => nt ⟨false,e⟩)
  obtain ⟨y,hy,by',rfl,s,t⟩ := b.occupied (fun e => nt ⟨true,e⟩)
  refine ⟨x,y,?_,rfl,?_⟩
  · intro eq
    have z := congrFun (ne (congrArg atom eq)) x
    simp [atom] at z
  intro E l
  change (Four.Path _ q.a q.b ↔ _) ∧ (Four.Path _ q.c q.d ↔ _)
  rw [p,r,s,t]
  exact ⟨B.single_path day l hx bx,B.single_path day l hy by'⟩

end RowQuad
end GMP.Panels.FrozenChart.Bag

