import NR15.Run.Pipe

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Pipe
variable {S : Type}


variable {q : Open S} {g : Advance S X} {d l r u : Mem S} {v w : S} {y : X}
    {xs ys zs : List X} {A K : ℝ}

inductive Supply (q : Open S) (g : Advance S X) (n : ℕ) : Mem S → List X → ℝ → Prop
  | nil (d : Mem S) : Supply q g n d [] 0
  | cons {d r : Mem S} {x : X} {xs : List X} {t b : ℝ} :
      Fetch q g n d r x t → Supply q g n r xs b → Supply q g n d (x::xs) (t+b)

theorem Supply.outside (h : Supply q g n d xs b) (p : n ≤ k) (v : S) :
    Supply q g n (store d k v) xs b := by
  induction h with
  | nil => exact .nil _
  | cons m _ ih => exact .cons (m.outside p v) ih

/-- K pays the fixed overhead of one batch, A is the budget
for a batch containing solely local operations. -/
inductive Service (q : Open S) (g : Advance S X) (K A : ℝ) (n : ℕ) :
    S → List X → List X → ℝ → Prop
  | nil (v : S) : Service q g K A n v [] [] 0
  | hold {v w : S} {x : X} {xs ys : List X} {t b : ℝ} :
      1 ≤ t → q (v,n) false t → (∀ z, g ((v,n),z) (w,x) t) →
      Service q g K A n w xs ys b → Service q g K A n v xs (x::ys) (t+b)
  | take {v w : S} {x y : X} {xs ys : List X} {t b : ℝ} :
      1 ≤ t → q (v,n) true t → g ((v,n),x) (w,y) t →
      Service q g K A n w xs ys b → Service q g K A n v (x::xs) (y::ys) (t+b)

theorem Service.short (h : Service q g K A n v xs ys b) : xs.length ≤ ys.length := by
  induction h with
  | nil => exact le_rfl
  | hold _ _ _ _ ih => exact ih.trans (Nat.le_succ _)
  | take _ _ _ _ ih => exact Nat.succ_le_succ ih

theorem Service.feed (h : Service q g K A n v xs ys b) (p : Supply q g n d xs t)
    (e : d n = v) : Supply q g (n+1) d ys (t+b) := by
  induction h generalizing t d with
  | nil =>
    cases p
    rw [zero_add]
    exact .nil _
  | @hold v w x xs ys c b z a l _ ih =>
    have f : Fetch q g (n+1) d (store d n w) x c := fun u =>
      .hold z (by simp only [call,e];exact a) ⟨w,by simp only [e];exact l u,rfl⟩
    rw [add_left_comm]
    exact .cons f (ih (p.outside le_rfl w) (store_same ..))
  | @take v w x y xs ys c b z a l _ ih =>
    cases p with
    | @cons _ r _ _ s d' f j =>
      have k : Fetch q g (n+1) d (store r n w) y (c+s) := fun u =>
        .take z (by simp only [call,e];exact a) (f u)
          ⟨w,by simp only [f.stable le_rfl,e];exact l,rfl⟩
      rw [show s+d'+(c+b)=c+s+(d'+b) from by ring]
      exact .cons k (ih (j.outside le_rfl w) (store_same ..))

inductive Plan (q : Open S) (g : Advance S X) (K A : ℝ) (d : Mem S) :
    ℕ → List X → Prop
  | zero : Plan q g K A d 0 []
  | step {n : ℕ} {xs ys : List X} {t : ℝ} :
      Plan q g K A d n xs → Service q g K A n (d n) xs ys t →
      t + xs.length * A ≤ ys.length * (K+A) + A → Plan q g K A d (n+1) ys

theorem Plan.fee (p : Plan q g K A d n xs) (h : 0 ≤ K) :
    ∃ t, Supply q g n d xs t ∧ t ≤ xs.length * (n*K+A) + n*A := by
  induction p with
  | zero => exact ⟨0,.nil _,by simp⟩
  | @step n xs ys t _ m e ih =>
    obtain ⟨c,g,v⟩ := ih
    refine ⟨_,m.feed g rfl,?_⟩
    have a := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr m.short)
      (mul_nonneg (Nat.cast_nonneg n) h)
    push_cast
    linarith only [a,v,e]

end Pipe

end NR15.Run
