import FastLDMI.Window.Circuit

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {A : Matrix V V K} {H : (V → K) → Prop} {S U : Finset V}
  {c f g b u v : V → K} {x y : K}

theorem wires_iff : Wires A S f g ↔ Reg (house A f g) (crop S) := by
  constructor
  · rintro test w ⟨p,r⟩
    have l (i : Bool) := r (inl i) (by simp [crop])
    simp only [row_eval] at l
    obtain ⟨z,x,y⟩ := test _ (w (inl false)) (w (inl true)) (crop_supp.mp p)
      (l false) (l true) (fun v => mul_eval (fun i a => r (inr i) (by simp [crop,a])))
    rintro ((_ | _) | i)
    · exact x
    · exact y
    exact congrFun z i
  intro h u x y p r t e
  let w : Bool ⊕ V → K := Sum.elim (fun i => if i then y else x) u
  have z : Null (house A f g) (crop S) w := by
    refine ⟨crop_supp.mpr p,?_⟩
    rintro ((_ | _) | i) m
    · rw [row_eval]; exact r
    · rw [row_eval]; exact t
    rw [col_eval,neg_eq_zero]
    have l := e (unitVec K i) (basis_supp (by simpa [crop] using m))
    rw [unit_dot,dot_unit,dot_unit] at l
    exact l
  exact ⟨funext (fun i => h _ z (inr i)),h _ z (inl false),h _ z (inl true)⟩

theorem beacon (a : Alt A) (h : Wires A S f g) : ∃ b, Beacon A S f g b := by
  let z : Bool ⊕ V → K := unitVec K (inl true)
  obtain ⟨w,p,r⟩ := (wires_iff.mp h).solve (house_alt a _ _) z
  have l (i : Bool) := r (inl i) (by simp [crop])
  simp [row_eval,z,delta] at l
  have fz : f ⬝ᵥ (w ∘ inr) = 0 := l.1
  have gz : g ⬝ᵥ (w ∘ inr) = 1 := l.2
  have q (i : V) (m : i ∈ S) : mv (house A f g) w (inr i) = 0 :=
    (r (inr i) (by simp [crop,m])).trans (by simp [z])
  have w0 := mul_eval q (crop_supp.mp p)
  rw [alternating a,fz,gz,mul_zero,mul_one,zero_add,zero_add] at w0
  refine ⟨w ∘ inr,h,crop_supp.mp p,fz,gz,?_⟩
  intro t u v
  simpa [v,w0] using mul_eval q u

end
end FastLDMI.Gliding
