import NR15.Tier.WireFresh

/-! A reused wire absorbs the shear by congruence. A reset on
a two-axis component is the same congruence on the ordinary legs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire.Trace
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset
variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {j : I} {c : I → F} {A B : Matrix I I F}
  {s w p : I → ℤ} {root a : I → I} {T : Board F I E V}
  {u v : I → I → F} {R : I → V → F} {M : Matrix I I F → Matrix I I F}
  {D : Trail V}

def lifted (T : Board F I E V) (j : I) (c : I → F) (R : I → V → F) (i : I) :=
  act (T.port j) (embed T.port c) (R i)

variable (r : Trace T root a A (singleShear j c B) v R)
  (h : T.Sound D s w root a p M) (g : Board.Shears s p a j c)
  (eq : ∀ i, u i = act j c (v i)) (alt : Alt B) (z : c j = 0)
include r h g eq alt z

theorem shift {U : Board F I E V}
    (names : U.names = T.names) (pins : U.port = T.port) (place : U.anchor = T.anchor)
    (form : U.mat = T.shifted j c)
    (pair : ∀ i k, lifted T j c R i (T.names.first k) ≠ 0 → root k = root i)
    (fixed : ∀ l : List I, Board.Saturated root {i | i ∈ l} →
      Wedge.push (extend (fun i => lifted T j c R i ∘ T.names.first)) (term F l) = term F l) :
    Trace U root a A B u (lifted T j c R) := by
  have e : embed T.port c (T.port j) = 0 := (embed_at T.port.injective _ _).trans z
  refine ⟨by rw [names,pins];exact r.inward,?_,?_,?_,?_,?_,by rw [names];exact pair,
    by rw [names];exact fixed⟩
  · intro i
    funext k
    rw [Function.comp_apply,pins,lifted,eq,act,act,embed_value,r.ports]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,Pi.single_apply,T.port.injective.eq_iff]
    exact congrArg (· + _) (congrFun (r.ports i) k)
  · intro i f
    rw [names,lifted,off (r.inward f j),r.empty]
  · intro i f
    rw [form,names,Board.shifted,action h.fits.alt,lifted,reverse e,
      Pi.neg_apply,embed_out (r.inward f),r.killed]
    simp
  · intro i k
    rw [form,Board.shifted,pairing h.fits.alt,lifted,lifted,reverse e,reverse e,
      r.form,pairing alt,eq,eq]
  intro i x b
  rw [place]
  by_cases n : x = T.port j
  · subst x
    rw [h.center]
    by_contra y
    rw [lifted,act,embed_value,r.ports,r.supported h (fun k y => (g.near k y).1) y,
      zero_smul,add_zero] at b
    exact y ((congrArg a (h.center j)).symm.trans (r.near _ _ b))
  rw [lifted,off n] at b
  exact r.near _ _ b

theorem reuse {e : E} (y : T.Reusable D a j e) (d : ℕ) :
    Trace (T.reuse j c e d) root a A B u (lifted T j c R) := by
  have v (i k : I) : lifted T j c R i (T.names.first k) = R i (T.names.first k) := by
    apply off
    rw [y.top]
    simp [Names.first,Names.extra]
  refine r.shift h g eq alt z rfl rfl rfl rfl (fun i k b => r.pair _ _ (by rwa [← v])) ?_
  have m : (fun i => lifted T j c R i ∘ T.names.first) = fun i => R i ∘ T.names.first :=
    funext fun i => funext (v i)
  rw [m]
  exact r.fixed

theorem reset (y : T.SimplePart root a s j) (d : ℕ) :
    Trace (T.reset a j d) root a A B u (lifted T j c R) := by
  have move (k : I) (e : c k ≠ 0) : root k = root j := y.mates _ (g.near k e).1
  have base (i : I) : lifted T j c R i ∘ T.names.first =
      rebase j (wiredPivot j c) (R i ∘ T.names.first) := by
    rw [rebase_eq]
    have p : embed T.port c ⬝ᵥ R i = c ⬝ᵥ (R i ∘ T.names.first) := by
      rw [embed_value]
      apply sum_congr rfl
      intro k _
      by_cases b : c k = 0
      · rw [b,zero_mul,zero_mul]
      simp only [Function.comp_apply,y.port h (g.near _ b).1]
    funext k
    rw [Function.comp_apply,lifted,act,act,p,y.port h (i:=j) rfl]
    simp [axis,Names.first,Pi.single_apply]
  refine r.shift h g eq alt z rfl rfl rfl (y.same_mat h c).symm ?_ ?_
  · intro i k b
    by_cases n : k = j
    · subst k
      by_contra h
      have p : wiredPivot j c ⬝ᵥ (R i ∘ T.names.first) = 0 := by
        apply sum_eq_zero
        intro k _
        by_cases w : wiredPivot j c k = 0
        · rw [w,zero_mul]
        exact mul_eq_zero_of_right _ (by
          by_contra e
          exact h ((y.mates k (g.near' k w).1).symm.trans (r.pair _ _ e)))
      exact b ((congrFun (base i) j).trans ((rebase_same _ _ _).trans p))
    exact r.pair i k (by
      have v := (congrFun (base i) k).trans (rebase_other n _ _)
      exact fun e => b (v.trans e))
  intro l w
  rw [← compose base,r.fixed l w]
  exact close_word z move l w

end NR15.Tier.Wire.Trace
