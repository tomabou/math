import FastLDMI.Coast.Wedge

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}
open Star
namespace Tail
variable (w : Tail h q B p H s)
include w


/-- HF3 on exactly the non-star portion of the last component.
No extra start positions are introduced in the scan. -/
theorem full (r : V → K) (z : ∀ i ∈ H, i ≠ p → ¬hit q B s (B i) r) :
    ∀ j ∈ s, r j = 0 := by
  let y := Arms.piece s r
  have nil (i) (n : i ∈ H) : y i = 0 := if_neg (disjoint_left.mp w.sep n)
  have stop : ¬sees h B (H ∪ s) (unitVec K p) y := by
    rintro ⟨d,u,k,v⟩
    have a : Real h (H ∪ s) d := ⟨u,k,nonempty_of_test v⟩
    have n : ¬Disjoint d H := by
      intro e
      have l : sees h B d (unitVec K p) y := ⟨_,Subset.rfl,k,v⟩
      exact l.nonzero fun i m => unit_supp p w.pivot i (disjoint_left.mp e m)
    obtain ⟨i,m,b,e⟩ := w.pack a n
    rw [e] at v
    by_cases t : (d ∩ s).Nonempty
    · have j : Real h s (d ∩ s) :=
        ⟨inter_subset_right,k.meet w.calm.fix w.calm_side.whole,t⟩
      have c := j.broken w.calm_side
      have f := ((w.wedge m b j).rep _ _).mp v
      rw [wedge_dot,dot_unit,dot_unit,nil _ w.pivot] at f
      have g : y ⬝ᵥ echo B (d ∩ s) (B i) ≠ 0 := by
        intro g; simp [g] at f
      apply z i m b
      have q₀ : sees h B s (B i) y := ⟨_,j.sub,j.legal,(c.signal _ _).mpr g⟩
      exact w.other.test.mp (q₀.change (fun _ l => ⟨rfl,if_pos l⟩))
    rw [not_nonempty_iff_eq_empty.mp t,union_empty,(w.twin m b).rep,wedge_dot,
      dot_unit,dot_unit,dot_unit,dot_unit,nil _ w.pivot,nil _ m] at v
    simp at v
  intro j n
  exact (show y j = r j from if_pos n).symm.trans
    (w.span _ (nil _ w.pivot) stop _ (mem_union_right _ n))


end Tail
end
end FastLDMI.Coast
