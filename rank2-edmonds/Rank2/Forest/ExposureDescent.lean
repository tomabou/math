import Rank2.Forest.ExposureDecide

/-! Find an exposed rectangle on two trails. Every successful
probe discards at least one edge of the remaining trails. -/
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


variable {E F : Fin m → Fin m → Prop}

theorem Rules.descent (h : Rules G q)
    (he : LeadsTo P (edge x r))
    (he₁ : ∀ {a b}, E a b → LeadsTo P (edge b a))
    (he₂ : ∀ {a b}, F a b → LeadsTo P (edge a b))
    (hk : ∀ u ∈ X, ∀ t ∉ X, ∀ k l, q i b (add P (corner x r u t k l)))
    (pu : Trail E X u x n) (pt : Trail F Xᶜ t r f)
    (c : ℕ) (hc : n+f ≤ c) :
    q i (3*c+1+b) (add P (bad x r u t)) := by
  induction c generalizing u t n f with
  | zero =>
    have e : n = 0 := by omega
    subst n
    cases pu
    exact h.noRow _ _ _ (fun e => he e.1) (fun e => e.2)
  | succ c ih =>
    cases pu with
    | here =>
      exact h.pay (b := 1+b) (by omega)
        (h.noRow _ _ _ (fun e => he e.1) (fun e => e.2))
    | @step _ k _ n hu hku p =>
      cases pt with
      | here =>
        exact h.pay (b := 1+b) (by omega)
          (h.noCol _ _ _ (fun e => he e.1) (fun e => e.2))
      | @step _ l _ f ht htl p' =>
        let R := 3*c+1+b
        have hg : 3*(c+1)+1+b = 1+(1+(1+R)) := by unfold R; omega
        rw [hg]
        apply h.testArc x r k t (fun e => he e.1)
        · exact h.reduce (by unfold R; omega)
            (fun e => ⟨e.1.1,e.2⟩) (ih p (.step ht htl p') (by omega))
        apply h.testArc x r u l (fun e => he e.1.1)
        · exact h.reduce (by unfold R; omega)
            (fun e => ⟨e.1.1.1,e.2⟩) (ih (.step hu hku p) p' (by omega))
        apply h.testArc x r k l (fun e => he e.1.1.1)
        · exact h.infer (fun e => ⟨e.1.1.1.1,e.2⟩) (ih p p' (by omega))
        refine h.reduce (b := b) (by unfold R; omega) ?_ (hk u hu t ht k l)
        intro K _ W hh
        have h₀ := hh.1.1.1.1
        exact ⟨h₀,he₁ hku h₀,he₂ htl h₀,hh.1.1.1.2,hh.1.1.2,hh.1.2,hh.2⟩

end Rank2.Expose.Play

