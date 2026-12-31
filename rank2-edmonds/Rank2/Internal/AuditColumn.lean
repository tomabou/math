import Rank2.Internal.AuditCrown

/-! Boundary searches in a row or a column are charged after
all inspected bits have been obtained. Each such search uses the
explicit linear sweep, on either the growing tree or the road tree. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose Expose.Play Expose.Device
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {x y r t u v l o : Fin m} {G : Roads m}
    {f : Gear d m (frames m)} {P : Claim m} {B : Crown x y r}

theorem diff (s : Recorded G o) (a : CrownInfo B) (he : (v,u) ∈ B.tree.arcs)
    (hl : l ∈ B.X) (hb : LeadsTo P B.top) (hn : LeadsTo P (bad v r u t))
    (ht : LeadsTo P (edge l t)) (hi : i ≤ m) (hc : phaseTwo m ≤ b) :
    game f G i (m+(m+(m+b))) P := by
  have h := rules f G
  apply h.scan (fun a => .edge a t)
  intro z
  by_cases e : z l = true
  · let T := {j | j ∈ B.X ∧ z j = true}
    apply compare x T B.X
    · intro hT
      apply h.pay (b := 1+b) (by have := x.isLt; omega)
      apply h.check (Quad v u r t)
      have hv : v ∈ T := hT.symm ▸ B.tree.inside he
      have hu : u ∈ T := hT.symm ▸ B.tree.inside (B.tree.symm he)
      exact h.impossible x (fun e => hn e.1.1
        (at_fits e.2 ((hb e.1.1).linked he)
          ((e.1.2 _).mp hv.2) ((e.1.2 _).mp hu.2)))
    intro hT
    apply border a.tree (show T ⊆ B.X from fun _ h => h.1) ⟨l,hl,e⟩ hT
    intro j hj k hk hjk
    exact h.reduce (by omega) (fun d =>
      ⟨(hb d.1).linked hjk,.inl ⟨(d.2 _).mp hj.2,fun f => hk.2 ⟨hk.1,(d.2 _).mpr f⟩⟩⟩)
      (turn s j k r t hi)
  exact h.impossible x (fun d => e ((d.2 _).mpr (ht d.1)))

theorem column (s : Recorded G o) (a : CrownInfo B) (he : (v,u) ∈ B.tree.arcs)
    (ht : t ∉ B.X) (h₀ : LeadsTo P B.top)
    (hn : LeadsTo P (bad v r u t)) (hi : i < m) (hb : phaseTwo m ≤ b)
    (hk : Later B f G (i+1) b) : game f G i (m+(m+(3*m+4+b))) P := by
  have h := rules f G
  apply h.known
  apply h.scan (fun j => .arc v r u j)
  intro z
  let T := {j | j ∉ B.X ∧ z j = true}
  by_cases hat : z t = true
  · by_cases hr : r ∈ T
    · exact h.pay (b := 1+b) (by omega) (h.noCol v r u
        (fun e => ((e.2 r).mp hr.2).1) (fun e => ((e.2 r).mp hr.2).2))
    apply border s (Set.subset_univ T) ⟨t,ht,hat⟩ (fun h => hr (h.symm ▸ Set.mem_univ _))
    intro j hj k hk' hjk
    by_cases hh : k ∈ B.X
    · exact h.pay (by omega)
        (diff s a he hh (fun e => h₀ e.1.1)
          (fun e => ((e.2 j).mp hj.2).2) (fun e => e.1.2 (G.symm hjk)) hi.le hb)
    refine h.pay (by omega) (advance s a he hj.1 (fun e => hr (e ▸ hj)) (fun e => h₀ e.1.1)
      (fun e => ((e.2 j).mp hj.2).2) ?_ (fun e => e.1.2 hjk) hi hb hk)
    exact fun e => not_not.mp (fun f => hk'.2 ⟨hh,(e.2 k).mpr
      ⟨((e.2 j).mp hj.2).1,f⟩⟩)
  exact h.impossible x (fun e => hat ((e.2 t).mpr
    ⟨((h₀ e.1.1).linked he).left,hn e.1.1⟩))

theorem row (s : Recorded G o) (a : CrownInfo B) (hu : u ∈ B.X) (ht : t ∉ B.X)
    (ha : (u,t) ∈ B.net.arcs) (hi : i < m) (hb : phaseTwo m ≤ b)
    (hk : Later B f G (i+1) b) : game f G i (7*m+5+b) B.top := by
  have h := rules f G
  rw [show 7*m+5+b = m+(m+(1+(m+(m+(3*m+4+b))))) by omega]
  apply h.scan (fun v => .arc x r v t)
  intro z
  let T := {j | j ∈ B.X ∧ z j = true}
  by_cases hau : z u = true
  · by_cases hx : x ∈ T
    · exact h.pay (b := 1+b) (by omega) (h.noRow x r t
        (fun e => ((e.2 x).mp hx.2).1) (fun e => ((e.2 x).mp hx.2).2))
    apply border a.tree (show T ⊆ B.X from fun _ h => h.1)
      ⟨u,hu,hau⟩ (fun e => hx (e.symm ▸ B.first))
    intro j hj k hk' hjk
    apply h.check (StepOne x j r t k)
    refine column s a (B.tree.symm hjk) ht (fun e => e.1.1) ?_ hi hb hk
    intro K _ W e
    have hg := (e.1.2 j).mp hj.2
    have hf : FitsCells W x r k t :=
      not_not.mp (fun f => hk'.2 ⟨hk'.1,(e.1.2 k).mpr ⟨hg.1,f⟩⟩)
    exact fun f => hg.2 (Good.propagate e.2 (v := 4) (r := 2) (u := 1) (t := 3) (x := 0)
      (e.1.1.adjacent _ hk'.1) f hf)
  exact h.impossible x (fun e => hau ((e.2 u).mpr (e.1.reached ha)))

end Rank2.Audit.Play
