import NR15.Root.Control

/-! Correctness of a leaf and a single return step, and a common
linear bound for both passes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Layers
open NR53 NR15.Run Finset RangeCheck
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T C A B : Finset I}
  {δ E : I → Finset I} {r : Mem ℕ}
  {m : Mem Bool} {z : Spool} {f : Forest.Data}
  {q : Mem Cell}
  {x : Stencil F} {μ : Mem ℕ} {u : Stack}
  {w : Wave}
  {s t : StackTrace} {l : Layer} {y : Desk}

theorem dark_base (g : Function.Injective e) (E : I → Finset I) : Base e E ∅ dark id := by
  refine ⟨Forest.initial _,fun i => by simp [dark],?_,by simp [Joined]⟩
  intro S h i w j b
  exact (g (show e j = e i from b)).symm ▸ w

def env (x : Stencil F) (e : I → ℕ) : Context F := (x,(DNS.names e).card)

theorem Valid.final (p : Valid K L δ e χ x μ A) (h : Live e (edges K δ) A w)
    (g : A ≠ univ) (b : w.2.2.1 = 0) :
    Returned K L δ e (env x e) s A (turn (call (env x e) s w)) := by
  have a : (rim (edges K δ) A).card = 0 := by
    rw [← card_image_of_injective _ p.numbered,← h.front.2,b]
  by_cases v : w.2.1 = 0
  · have r : A = ∅ := card_eq_zero.mp (h.total.symm.trans v)
    right
    rw [r]
    refine ⟨fun S t y => ?_,s,dark,id,.self _,?_,dark_base p.numbered _⟩
    · obtain ⟨i,m⟩ := y.1
      exact (notMem_empty _) (t m)
    simp [turn,call,v]
  have y := finish p.links (card_eq_zero.mp a) (card_pos.mp (h.total ▸ Nat.pos_of_ne_zero v)) g
  left
  have t : turn (call (env x e) s w) = finishWith (env x e) (direct w.1) := by
    simp [turn,call,v]
  rw [t]
  exact ⟨rfl,Found.direct y h.active⟩

theorem Valid.ret (p : Valid K L δ e χ x μ A) (b : Matches (push s l) t)
    (n : ∀ S ⊆ core (edges K δ) A, ¬Proper L K S) {v : Report} {f : Mem ℕ}
    (g : Base e (edges K δ) A v.1 r)
    (d : Desk.Valid (sparseTrial K L A) δ e v.2.1 f)
    (u : World.Verdict (sparseTrial K L A) e v.2 f) :
    Returned K L δ e (env x e) s A (back (resume (env x e) t y) v) := by
  change Returned _ _ _ _ _ _ _ (if World.accept v.2 (DNS.names e).card then
    finishWith (env x e) (component v.2) else resume (env x e) (pop t) v.1)
  unfold World.Verdict at u
  split at u
  next z =>
    rw [ite_eq_left z]
    exact Or.inl ⟨rfl,Found.component u d.forest⟩
  next z =>
    rw [ite_eq_right z]
    refine Or.inr ⟨?_,_,_,_,b.prev.2.2,rfl,g⟩
    intro S m h
    rcases remains p.links h m with c|w
    · exact u S c
    exact n _ w h

def full (n d : ℕ) : ℝ := 1+4*d*rate n 0
theorem accumulate {k t d : ℕ} (a : 0 < d) (b : k+d=t) :
    rate n d + (full n k + rate n d) ≤ full n t := by
  have h : rate n d = (d+1:ℝ)*rate n 0 := by
    simp only [rate,cost,Engine.time,Nat.cast_mul,Nat.cast_add,Nat.cast_zero,Nat.cast_one]
    ring
  rw [h,← b]
  unfold full
  push_cast
  nlinarith [show (1:ℝ) ≤ d by exact_mod_cast a, rate_pos n 0]

end NR15.Root.DNS.Layers
