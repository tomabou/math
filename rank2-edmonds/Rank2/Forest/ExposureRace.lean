import Rank2.Forest.ExposureExpand

/-! Choice of the outer trail. If it first touches the
inner set at a nonneighbor we can extend immediately,
otherwise the last two edges go through y. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Play
open Internal Internal.Cut
open Rank2.Prime (Edge H)
open scoped Classical

variable {m i j n b c f : ℕ} {K : Type} [Field K]
    {x y u v r t k l w : Fin m} {W Z : Cells m K}
    {X Y : Set (Fin m)}

variable {G : Roads m} {q : Game m} {P Q : Claim m}


theorem Trail.last {E : Fin m → Fin m → Prop} (p : Trail E X t r n) : r ∈ X := by
  induction p with
  | here _ h => exact h
  | step _ _ _ ih => exact ih

namespace Rules
variable (h : Rules G q)
include h

theorem race {F : Fin m → Fin m → Prop} (B : Basin x y r)
    (hu : u ∈ B.X) (hbit : (u,t) ∈ B.net.arcs)
    (pt : Trail F B.Xᶜ t r f) (hf : f ≤ m+2)
    (hb : LeadsTo P B.top)
    (he : ∀ {a b}, F a b → LeadsTo P (edge a b))
    (hi : i < 2*m) (hk : B.Next q (i+1) b) :
    q i (8*m+9+b) P := by
  obtain ⟨n,hn,pu⟩ := B.tree.trail hu B.first
  refine h.reduce (b := 3*(2*m+2)+1+(m+(1+(m+(1+b))))) (by omega)
    (Q := add P (bad x r u t)) (fun e => ⟨e,((hb e).reached hbit).2⟩) ?_
  refine h.descent (fun e => (hb e).pivot.left)
    (fun ha => fun e => (hb e).live (B.tree.symm ha)) he ?_ pu pt (2*m+2) (by omega)
  exact fun _ hu _ ht k l => h.infer (hb.both _) (h.touch B hu ht k l hi hk)

theorem splice (B : Basin x y r)
    (hu : u ∈ B.X) (hbit : (u,t) ∈ B.net.arcs)
    (pt : Trail (Graph G.arcs) B.Xᶜ t w f) (hf : f ≤ m)
    (hw : w ∉ B.X) (hl : l ∈ B.X) (he : Graph G.arcs w l)
    (hi : i < 2*m) (hk : B.Next q (i+1) b) (hk' : B.Next q i b) :
    q i (1+(1+(8*m+9+b))) (add B.top (Play.known G)) := by
  apply h.testEdge y w
  · apply h.check (Trio w y r)
    let F := fun a b => Graph G.arcs a b ∨ a = w ∧ b = y ∨ a = y ∧ b = r
    have pw : Trail F B.Xᶜ w r 2 :=
      .step hw (.inr (.inl ⟨rfl,rfl⟩)) (.step B.avoids (.inr (.inr ⟨rfl,rfl⟩))
        (.here r B.outside))
    apply h.race B hu hbit ((pt.mono (fun _ _ e => Or.inl e)).append pw)
      (by omega) (fun e => e.1.1.1) _ hi hk
    rintro a b (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact fun d => d.1.1.2 e
    · exact fun d => Good.reverse d.2 (i := 1) (j := 0) d.1.2
    exact fun d => d.1.1.1.pivot.right
  exact h.pay (by omega) (h.expand B hl hw (fun e => e.1.1)
    (fun e => e.1.2 (G.symm he)) (fun e => e.2) hk')

theorem basinStep (B : Basin x y r) (hi : i < 2*m)
    (hk : B.Next q (i+1) b) (hk' : B.Next q i b) :
    q i (8*m+11+b) B.top := by
  obtain ⟨u,hu,t,ht,_,hbit⟩ := B.cross
  obtain ⟨n,hn,p⟩ := G.trail (show t ∈ Set.univ from trivial) (show r ∈ Set.univ from trivial)
  obtain ⟨s,f,hf,pt,hend⟩ := p.stop ht
  apply h.known
  rcases hend with e|⟨l,hl,he⟩
  · subst s
    exact h.pay (by omega) (h.race B hu hbit pt (by omega)
      (fun e => e.1) (fun hg => fun e => e.2 hg) hi hk)
  exact h.pay (by omega) (h.splice B hu hbit pt (by omega)
    pt.last hl he hi hk hk')

end Rules
end Rank2.Expose.Play

