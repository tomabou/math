import Rank2.OnlineExtension.Settle
import Rank2.UniformDense.Fill

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

open UniformDense (fill fill_ok fillW)
variable [Fact p.Prime]

/-- Read the base-p digit from the scanned residues and apply one
column per step. Digits are extracted from least to most significant. -/
def form (z : Vector K d) (hp : p < d) : List (K × K) → ℕ → Run K
  | [],_ => .step 0 8
  | (b,_)::l,i =>
    let j : Fin d := ⟨i%p,(Nat.mod_lt i (Fact.out : p.Prime).pos).trans hp⟩
    let t := form z hp l (i/p)
    ⟨z.get j*b+t.val,t.work+32,t.peak⟩

theorem form_ok {z : Vector K d} (hp : p < d) (hz : ∀ i, z.get i = (i.val:K))
    (B : List (K × K)) (i : ℕ) :
    Post (form z hp B i) (8+B.length*32) 0 (fun y => y = digits p B i) := by
  induction B generalizing i with
  | nil => exact ⟨rfl,by simp [form,Run.step],le_rfl⟩
  | cons a l ih =>
    obtain ⟨b,t⟩ := a
    have h := ih (i/p)
    refine ⟨?_,?_,h.peak⟩
    · simp only [form,digits,hz,h.val]
    · simp only [form,List.length_cons,Nat.succ_mul l.length]
      exact Nat.add_le_add_right h.work _

namespace Pool
variable [CharP K p] {s : Pool K p d} {z : Vector K d}

def elements (s : Pool K p d) (z : Vector K d) (hp : p < d) (n : ℕ) :
    Run (Vector K n) :=
  fill (fun i => form z hp s.cols i.val)

omit [CharP K p] in
theorem elements_ok (s : Pool K p d) (hp : p < d)
    (hz : ∀ i, z.get i = (i.val:K)) (n : ℕ) :
    Post (s.elements z hp n) (64*(n+1)*limit d) 0
      (fun t => ∀ i, t.get i = digits p s.cols i.val) := by
  refine (fill_ok (n:=n) (f:=fun i => form z hp s.cols i.val)
    (P:=fun i y => y = digits p s.cols i.val) (fun i => form_ok hp hz _ _)).mono ?_ le_rfl
  have h := s.bound
  rw [s.length] at h
  have h₁ : 1 ≤ limit d := by unfold limit;omega
  have ht := Nat.mul_le_mul_left n h
  have hu := Nat.mul_le_mul_left n h₁
  unfold fillW
  ring_nf at hu ht ⊢
  omega

theorem inject (s : Pool K p d) (hp : p < d)
    (hz : ∀ i, z.get i = (i.val:K)) (h : n ≤ s.card) :
    Function.Injective (s.elements z hp n).val.get := by
  intro i j he
  have hx := (s.elements_ok hp hz n).val
  rw [hx,hx] at he
  rw [s.eqn] at h
  exact Fin.ext (unique s.valid (i.isLt.trans_le h) (j.isLt.trans_le h) he)

end Pool

end Rank2.OnlineExtension.Span
