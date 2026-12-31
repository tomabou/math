import NR53.DeckPrepare
import NR53.DeckShape
import NR53.RecoveryRegion

/-! Convert genuine counts of the selected slots and original directions to the local time budget of the recovery traversal. The two scans per direction have not been charged to the compressed size. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute
variable {F : Type} [Field F]
namespace Deck
variable {x : Deck} {b : Bool} {i k j u : ℕ}
variable [DecidableEq F] {I : Type*} {T : I → ℝ} {X : Type}
open Pool
variable {W : Type}

variable {δ : ℝ} {z : Region}

omit [DecidableEq F] in
theorem allowance (h : 0 < δ) (s : Sides z.a z.c z.d z.N (x.pool true F) (x.pool false F))
    (a : x.1 ≤ z.N+2) :
    (∀ b, Limit x b (z.own δ)) ∧ (x.t true:ℝ)*x.t false ≤ z.own δ := by
  have p := z.shape
  have u := (cover h z.localBox).2.1
  change (areaAt z.a z.c z.d z.N:ℝ) ≤ z.cost δ at u
  have w (n : ℕ) (e : n ≤ 40*areaAt z.a z.c z.d z.N) : (n:ℝ) ≤ z.own δ := by
    have t : (n:ℝ) ≤ 40*(areaAt z.a z.c z.d z.N:ℝ) := by exact_mod_cast e
    unfold Region.own
    linarith only [t,u,z.pos h]
  have r := p.one
  have l := p.le
  have e : x.n false = x.n true := s.same
  have m : x.n true ≤ 4*(z.c+1) := s.small
  have y : x.t true ≤ 8*z.m := (s.bounds p).2.1
  have t : x.t false ≤ 8*z.N := (s.bounds p).2.2.1
  have c : z.N ≤ areaAt z.a z.c z.d z.N := by
    unfold areaAt; nlinarith
  constructor
  · intro b
    refine ⟨z.own_pos h,w _ (by omega),w _ (by cases b <;> omega),?_⟩
    have q := Nat.mul_le_mul (show x.n b ≤ 4*(z.c+1) by cases b <;> omega)
      (show x.1+1 ≤ 4*z.N by omega)
    have g : x.n b*(x.1+1) ≤ 40*areaAt z.a z.c z.d z.N := by
      unfold areaAt; nlinarith only [q,Nat.zero_le (z.a*z.d),Nat.zero_le (z.c*z.N),Nat.zero_le z.N]
    exact_mod_cast w _ g
  exact_mod_cast w (x.t true*x.t false) (s.area p)

theorem paid (h : 0 < δ) (a : I → Feed F W) (z : I → Region)
    (u : ∀ i, (a i).1.1 ≤ (z i).N+2)
    (s : ∀ i, Sides (z i).a (z i).c (z i).d (z i).N
      ((a i).1.pool true F) ((a i).1.pool false F)) :
    Paid F a (fun i => emit (a i)) (fun i => (z i).own δ) :=
  paid_emit a (fun i => (allowance h (s i) (u i)).1) (fun i => (allowance h (s i) (u i)).2)

end Deck
end NR53.Recovery
