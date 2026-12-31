import Rank2.Forest.ExposureColumn

/-! A row-boundary probe and one local propagation step
reduce the first phase to a column scan. -/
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

theorem row (B : Crown x y r) (hu : u ∈ B.X) (ht : t ∉ B.X) (ha : (u,t) ∈ B.net.arcs)
    (hi : i < m) (hb : second m ≤ b) (hk : B.Next q (i+1) b) :
    q i (3*m+5+b) B.top := by
  have h₁ : 3*m+5+b = m+(1+(m+(m+(1+(1+(1+(1+b))))))) := by omega
  rw [h₁]
  apply h.scan (fun v => .arc x r v t)
  intro a
  let T := {j | j ∈ B.X ∧ a j = true}
  by_cases hau : a u = true
  · by_cases hx : x ∈ T
    · exact h.noRow x r t (fun e => ((e.2 x).mp hx.2).1) (fun e => ((e.2 x).mp hx.2).2)
    obtain ⟨j,hj,k,hk',hjk⟩ := B.tree.linked.edge (show T ⊆ B.X from fun _ h => h.1)
      ⟨u,hu,hau⟩ (fun e => hx (e.symm ▸ B.first))
    apply h.check (StepOne x j r t k)
    refine h.column B (B.tree.symm hjk) ht (fun e => e.1.1) ?_ hi hb hk
    intro K _ W e
    have g := (e.1.2 j).mp hj.2
    have hf : FitsCells W x r k t :=
      not_not.mp (fun f => hk'.2 ⟨hk'.1,(e.1.2 k).mpr ⟨g.1,f⟩⟩)
    exact fun f => g.2 (Good.propagate e.2 (v := 4) (r := 2) (u := 1) (t := 3) (x := 0)
      (e.1.1.adjacent _ hk'.1) f hf)
  exact h.impossible x (fun e => hau ((e.2 u).mpr (e.1.reached ha)))

theorem first (B : Crown x y r) (n : ℕ) (hn : m ≤ B.X.ncard+n) (hi : i+n ≤ m) :
    q i ((3*m+5)*n+second m) B.top := by
  induction n generalizing B i with
  | zero => have := proper B.X B.outside; omega
  | succ n ih =>
    by_cases he : B.X = {r}ᶜ
    · apply h.finish x y r
      exact fun e => .inl ⟨r,fun j hj => e.adjacent _ (he.symm ▸
        (show j ∈ ({r}ᶜ : Set (Fin m)) from hj))⟩
    obtain ⟨u,hu,t,ht,_,ha⟩ := B.net.cross B.first B.second B.outside he
    rw [Nat.mul_succ,add_comm _ (3*m+5),add_assoc]
    exact h.row B hu ht ha (by omega) (by omega) (fun D hD => ih D (by omega) (by omega))

end Rules
end Rank2.Expose.Play

