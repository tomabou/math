import Rank2.Forest.ExposureAdd

/-! Inspect the failed pivot equations in one column. The
first edge crossing their support either gives a five-site
move or meets the current crown. -/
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


namespace Rules
variable (h : Rules G q)
include h

theorem scan (f : Fin m → Tag m)
    (hk : ∀ a : Fin m → Bool, q i b (add P (allAnswers f a))) :
    q i (m+b) P := by
  simpa using h.inspect f hk

theorem difference (B : Crown x y r) (he : (v,u) ∈ B.tree.arcs)
    (hl : l ∈ B.X) (hb : LeadsTo P B.top) (hn : LeadsTo P (bad v r u t))
    (ht : LeadsTo P (edge l t)) (hi : i ≤ m) (hc : second m ≤ b) :
    q i (m+(1+b)) P := by
  apply h.scan (fun a => .edge a t)
  intro a
  by_cases e : a l = true
  · let T := {j | j ∈ B.X ∧ a j = true}
    by_cases hT : T = B.X
    · apply h.check (Quad v u r t)
      have hv : v ∈ T := hT.symm ▸ B.tree.inside he
      have hu : u ∈ T := hT.symm ▸ B.tree.inside (B.tree.symm he)
      exact h.impossible x (fun e => hn e.1.1
        (at_fits e.2 ((hb e.1.1).linked he)
          ((e.1.2 _).mp hv.2) ((e.1.2 _).mp hu.2)))
    obtain ⟨j,hj,k,hk,hjk⟩ := B.tree.linked.edge (show T ⊆ B.X from fun _ h => h.1)
      ⟨l,hl,e⟩ hT
    exact h.reduce (by omega) (fun d =>
      ⟨(hb d.1).linked hjk,.inl ⟨(d.2 _).mp hj.2,fun f => hk.2 ⟨hk.1,(d.2 _).mpr f⟩⟩⟩)
      (h.turn j k r t hi)
  exact h.impossible x (fun d => e ((d.2 _).mpr (ht d.1)))

theorem column (B : Crown x y r) (he : (v,u) ∈ B.tree.arcs)
    (ht : t ∉ B.X) (h₀ : LeadsTo P B.top)
    (hn : LeadsTo P (bad v r u t)) (hi : i < m) (hb : second m ≤ b)
    (hk : B.Next q (i+1) b) :
    q i (m+(m+(1+(1+(1+(1+b)))))) P := by
  apply h.known
  apply h.scan (fun a => .arc v r u a)
  intro a
  let T := {j | j ∉ B.X ∧ a j = true}
  by_cases hat : a t = true
  · by_cases hr : r ∈ T
    · exact h.pay (b := 1+b) (by omega) (h.noCol v r u
        (fun e => ((e.2 r).mp hr.2).1) (fun e => ((e.2 r).mp hr.2).2))
    obtain ⟨j,hj,k,hk',hjk⟩ := G.linked.edge (Set.subset_univ T) ⟨t,ht,hat⟩
      (fun h => hr (h.symm ▸ Set.mem_univ _))
    by_cases hh : k ∈ B.X
    · exact h.pay (by omega)
        (h.difference B he hh (fun e => h₀ e.1.1)
          (fun e => ((e.2 j).mp hj.2).2) (fun e => e.1.2 (G.symm hjk)) hi.le hb)
    refine h.grow B he hj.1 (fun e => hr (e ▸ hj)) (fun e => h₀ e.1.1)
      (fun e => ((e.2 j).mp hj.2).2) ?_ (fun e => e.1.2 hjk) hi hb hk
    exact fun e => not_not.mp (fun f => hk'.2 ⟨hh,(e.2 k).mpr
      ⟨((e.2 j).mp hj.2).1,f⟩⟩)
  exact h.impossible x (fun e => hat ((e.2 t).mpr
    ⟨((h₀ e.1.1).linked he).left,hn e.1.1⟩))

end Rules
end Rank2.Expose.Play

