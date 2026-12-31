import Rank2.OnlineExtension.Gather

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExtension.Span
open Online
open UniformDense (Post)
variable {d m n p e q a b c i j k u v r w N : ℕ}
variable {K : Type} [Field K] {x y z : K} {B : List (K × K)}

namespace Pool
variable {α : Type}

/-- Sparse traversal. The work of each supplied body is added in full.
The two uses below range over the saved generators, never the whole field. -/
def visit (f : α → Pool K p d → Run (Pool K p d)) :
    List α → Pool K p d → Run (Pool K p d)
  | [],s => .step s 8
  | a::l,s => chain (f a s) (visit f l)

theorem visit_ok {f : α → Pool K p d → Run (Pool K p d)}
    {P : α → Pool K p d → Prop}
    (preserve : ∀ {s t : Pool K p d} {x}, Grows s t → P x s → P x t)
    (hf : ∀ x s, Post (f x s) w 0 (fun t => Grows s t ∧ P x t)) (l : List α) (s : Pool K p d) :
    Post (visit f l s) (l.length*(w+16)+8) 0 (fun t => Grows s t ∧ ∀ x ∈ l, P x t) := by
  induction l generalizing s with
  | nil => exact ⟨⟨s.refl,by simp⟩,by simp [visit,Run.step],le_rfl⟩
  | cons a l ih =>
    have ht := hf a s
    have hu := ih (f a s).val
    refine ⟨⟨ht.val.1.trans hu.val.1,fun x hx => ?_⟩,?_,max_le ht.peak hu.peak⟩
    · rcases List.mem_cons.mp hx with rfl|h
      · exact preserve hu.val.1 ht.val.2
      exact hu.val.2 _ h
    · simp only [visit,chain,List.length_cons,Nat.succ_mul l.length]
      have ha := ht.work
      have hb := hu.work
      omega

variable [Fact p.Prime] [DecidableEq K]

def pairs (L : List (K × K)) (s : Pool K p d) : Run (Pool K p d) :=
  visit (fun x => visit (fun y t => UniformDense.tick 16 (t.insert (x.1*y.1))) L) L s

theorem pairs_ok (hp : p < d) (s : Pool K p d) :
    Post (pairs s.cols s) (256*limit d^4) 0
      (fun t => Grows s t ∧ ∀ x ∈ s.cols, ∀ y ∈ s.cols, t.Known (x.1*y.1)) := by
  have h := visit_ok
    (f:=fun x : K × K => visit (fun y t => UniformDense.tick 16 (t.insert (x.1*y.1))) s.cols)
    (P:=fun x t => ∀ y ∈ s.cols, t.Known (x.1*y.1))
    (fun h pa y hy => h.known (pa y hy))
    (fun x t => visit_ok
      (P:=fun y : K × K => fun t => t.Known (x.1*y.1))
      (fun h => h.known) (fun y u => (insert_ok hp u (x.1*y.1)).tick 16) s.cols t)
    s.cols s
  refine h.mono ?_ le_rfl
  have hl := s.bound
  rw [s.length] at hl
  have h₁ : 1 ≤ limit d := by unfold limit;omega
  have h₂ := Nat.pow_le_pow_right h₁ (show 2 ≤ 4 by decide)
  have h₃ := Nat.pow_le_pow_right h₁ (show 1 ≤ 4 by decide)
  have h₄ := Nat.pow_le_pow_right h₁ (show 0 ≤ 4 by decide)
  calc
    _ ≤ limit d * (limit d * (16+128*limit d^2+16)+8+16)+8 := by gcongr
    _ ≤ _ := by
      rw [pow_one] at h₃
      rw [pow_zero] at h₄
      ring_nf
      omega

end Pool

end Rank2.OnlineExtension.Span
