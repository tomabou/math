import NR15.Tier.WireTrace

/-! The new outer end takes the sheared coordinate and the new
inner tip takes zero. This is the unique elimination lift. -/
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

theorem embed_value (l : I ↪ V) (x : I → F) (y : V → F) :
    embed l x ⬝ᵥ y = x ⬝ᵥ (y ∘ l) := by rw [dotProduct_comm,dot_embed,dotProduct_comm]

theorem on_pins {C : Matrix I I F} (r : Trace T root a A C v R)
    (h : T.Sound D s w root a p M) (i k) (e : v i k ≠ 0) :
    a k = a i := by
  rw [← r.ports] at e
  rw [← h.center k]
  exact r.near _ _ e

theorem supported {C : Matrix I I F} (r : Trace T root a A C v R)
    (h : T.Sound D s w root a p M) {f : I → F} (y : ∀ k, f k ≠ 0 → a k = a j)
    {i} (m : a j ≠ a i) : f ⬝ᵥ v i = 0 := by
  apply sum_eq_zero
  intro k _
  by_cases b : f k = 0
  · rw [b,zero_mul]
  exact mul_eq_zero_of_right _ (by
    by_contra e
    exact m ((y k b).symm.trans (r.on_pins h i k e)))

variable (r : Trace T root a A (singleShear j c B) v R)
  (h : T.Sound D s w root a p M) (g : Board.Shears s p a j c)
  (eq : ∀ i, u i = act j c (v i)) (alt : Alt B)
include r h g eq alt

theorem fresh (d : ℕ) :
    Trace (T.build s p a j c d) root a A B u
      (fun i => Skew.cons (wiredPivot j c ⬝ᵥ v i) (Skew.cons 0 (R i))) := by
  have e (i : I) : embed T.port (wiredPivot j c) ⬝ᵥ R i = wiredPivot j c ⬝ᵥ v i := by
    rw [embed_value,r.ports]
  have k (i : I) : (T.build s p a j c d).mat *ᵥ
      Skew.cons (wiredPivot j c ⬝ᵥ v i) (Skew.cons 0 (R i)) =
      Skew.cons 0 (Skew.cons 0 (T.mat *ᵥ R i)) := by
    change stopper T.mat (embed T.port (wiredPivot j c)) 0 *ᵥ _ = _
    rw [stopper_action,e]
    simp
  refine ⟨?_,?_,?_,?_,?_,?_,r.pair,r.fixed⟩
  · rintro (_|e) i
    · change some none ≠ promote T.port j i
      by_cases l : i = j
      · rw [l,promote_at];simp
      rw [promote_ne l];simp [oldAt]
    change oldAt (T.names.extra e true) ≠ promote T.port j i
    exact fun b => r.inward e i (promote_old.mp b).2
  · intro i
    funext x
    change Skew.cons _ _ (promote T.port j x) = _
    rw [eq]
    by_cases l : x = j
    · rw [l,promote_at,at_center];rfl
    rw [promote_ne l,off l,← r.ports]
    rfl
  · rintro i (_|e)
    · rfl
    exact r.empty _ _
  · intro i e
    rw [k]
    cases e
    · rfl
    exact r.killed _ _
  · intro i l
    rw [r.form,k,dot_cons,dot_cons,eq,eq,pairing alt]
    simp
  intro i x w
  rcases x with _|(_|x)
  · change a j = _
    by_contra b
    exact w (r.supported h (fun k y => (g.near' k y).1) b)
  · exact (w rfl).elim
  exact r.near _ _ w

end NR15.Tier.Wire.Trace
