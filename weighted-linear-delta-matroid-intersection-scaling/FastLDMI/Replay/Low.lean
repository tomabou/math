import FastLDMI.Replay.State

/-! # Child views of the first-meeting contact matrix -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Replay
open Polar Arbor Unroll
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {P Q : Input V K} {C : V → Prop} {e : U → V} {D : Finset V}
  {L M N A : Matrix V V K} {x y : Stripe V K} {b : Bed V K} {T : Store V K}

structure Layer (x : Stripe V K) (L : Matrix V V K) (C : V → Prop)
    (b : Bed V K) (M : Matrix V V K) : Prop where
  fiber : ∀ i, C i → group x i = region C b.m (b.m i)
  old : ∀ i, C i → Agrees (region C b.m (b.m i)) b.q x.q M L

namespace Layer
variable (v : Layer x L C b M)
include v

omit [Fintype V] [Field K] [DecidableEq V] in
theorem same {i j : V} (u : C i) (w : C j) : x.m i = x.m j ↔ b.m i = b.m j := by
  change group x j i ↔ _
  rw [v.fiber j w]
  exact ⟨fun t => t.2,fun h => ⟨u,h⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem localMap (a : LocalTo x.m N) : Borderless C N := by
  intro i j n
  have h := a n
  refine ⟨fun w => ?_,fun w => ?_⟩
  · have g : group x i j := h.symm
    rw [v.fiber i w] at g; exact g.1
  have g : group x j i := h
  rw [v.fiber j w] at g; exact g.1

variable (a : Match P Q D x y L N) (c : Seen Q x N A C)
include a

omit [Fintype V] in
theorem copies (A : Matrix V V K) :
    Copies P Q C D b (snapshot y A) M N := by
  intro i w
  have h := a.stamp i
  rw [v.fiber _ w] at h
  exact h.left (v.old i w).reverse

include c in
theorem overlay : Overlay Q C b (snapshot y A) N := by
  refine ⟨fun i _ => a.fixed i,fun i j u t => (a.same i j).trans (v.same u t),
    fun i j u t n => (v.same u t).mp (a.block n),?_⟩
  intro U _ _ e s
  have u := (v.localMap a.block).sub_basis s a.unit (-Q.mat)
  change (Table.inBasis N (-Q.mat)).submatrix e e = Table.inBasis (N.submatrix e e) (-(Q.mat.submatrix e e)) at u
  rw [exterior,← u]
  ext i j
  dsimp only [snapshot,marked,submatrix_apply,of_apply,Function.comp_apply]
  simp only [a.same,← v.same (s.mem i) (s.mem j)]
  split
  · rfl
  exact c _ _ (s.mem i) (s.mem j) (by assumption)

end Layer

omit [Fintype V] [Field K] [DecidableEq V] in
theorem full (T : Store V K) (L : Matrix V V K) : Layer (stripe T) L All T.toBed L :=
  ⟨fun _ _ => group_full _ _,fun _ _ => ⟨fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩

theorem assembled (v : Match P Q D (stripe T) y L N) (c : Seen Q (stripe T) N A All) :
    Assembled P Q D T.toBed (snapshot y A) L N :=
  ⟨(full _ _).overlay v c,(full _ _).copies v A⟩

end
end FastLDMI.Replay
