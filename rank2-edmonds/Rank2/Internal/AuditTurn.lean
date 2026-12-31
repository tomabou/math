import Rank2.Internal.AuditRace

/-! Transition between the two phases. A fresh directed forest is
needed on the switched pair, and the undirected road tree is rooted
at the new pole. Both quadratic procedures are invoked just once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {G : Roads m} {o : Fin m}
    {f : Gear d m (frames m)}

def phaseTwo (m : ℕ) := 1+(1+(m*m+(m*m+(m*m+(m*m+(m+((11*m+12)*m)))))))

theorem enter (s : Recorded G o) (x y r t : Fin m) (hi : i ≤ m) :
    game f G i (1+(m*m+(m*m+(m*m+(m*m+(m+((11*m+12)*m)))))))
      (flipSide x y r t) := by
  have h := rules f G
  apply h.check (Quad x y r t)
  by_cases hv : Valid x y r t
  · obtain ⟨hxy,hxr,hyr,hxt,hyt,htr⟩ := hv
    apply network x r t (fun e => ⟨e.1.1.left,hxt,htr⟩)
    intro N d
    apply recenter s r
    intro p hp
    apply init_pair x t hxt
    intro T e hT
    let B : Basin x y r := ⟨t,{x,t},by simp,by simp,by simp [Ne.symm hxy,hyt],
      by simp [Ne.symm hxr,Ne.symm htr],hyr,T,N⟩
    refine h.infer ?_ (basin (B := B) s ⟨e,d⟩ hp m (by omega) (by omega))
    intro K _ W he
    have f := he.1.1
    have g := he.1.2
    refine ⟨f.1,he.2,?_,?_⟩
    · intro u v hu
      rcases hT hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact f.2.1
      exact Good.reverse g (i := 0) (j := 3) f.2.1
    intro u hu
    rcases Set.mem_insert_iff.mp hu with hu|hu
    · subst u; exact f.1.small
    have hu' : u = t := hu
    subst u
    exact fun hz => f.1.small ((Good.same g (x := 0) (u := 3) (y := 1)
      (Good.absent g f.1.small) f.2.2 f.2.1).trans hz)
  exact h.impossible x (fun e => hv (endpoints e.1 e.2))

theorem turn (s : Recorded G o) (x y r t : Fin m) (hi : i ≤ m) :
    game f G i (phaseTwo m) (switching x y r t) := by
  have h := rules f G
  apply h.testEdge x t
  · exact h.infer (fun e => ⟨e.1.1,e.2,(Or.resolve_right e.1.2
      (fun g => g.2 e.2)).2⟩) (enter s x y r t hi)
  exact h.infer (fun e => ⟨e.1.1.swap,(Or.resolve_left e.1.2
    (fun g => e.2 g.1)).1,e.2⟩) (enter s y x r t hi)

end Rank2.Audit.Play
