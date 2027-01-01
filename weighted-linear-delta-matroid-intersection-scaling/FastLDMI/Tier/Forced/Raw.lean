import FastLDMI.Tier.Forced.History

/-! # Recover the scalar probe response and reverse the smaller free fans -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Forced
open Visible Pass Arbor Traverse Stream Focus Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}
  {z : Route.Locus t F} {M : Sq K m} {R : Matrix V V K}
  {X Y : Square K m k} {W : Rect K k m}
  {o : Adapt.Output K k m} {s₀ : Adapt.Stage K m}
  {f : Fin m → K} {q₀ : Fin m → ℤ}


theorem response (d : Regular t F) (v : idle t e D F α)
    (a : Trial.Answers e F X D W) (h : insideRow e F α (column α X)) :
    ∃ c : K, c ≠ 0 ∧ W α = c • column α X := by
  obtain ⟨y,p,b,w⟩ := a α
  rw [ticket d v.1,empty v] at p
  rw [empty v] at w
  have u (i : Fin m ⊕ Fin (k+k)) (r : i ≠ inr (right α)) : y i = 0 := by
    apply p.1
    cases i <;> simp_all only [inl_mem_disjSum,inr_mem_disjSum,mem_singleton,
      notMem_empty,inr.injEq,not_false_eq_true]
    exact fun h => r (congrArg inr h)
  refine ⟨y (inr (right α)),?_,?_⟩
  · intro g
    apply b
    ext i
    by_cases t : i = inr (right α)
    · subst i; exact g
    exact u _ t
  rw [w]
  ext i
  by_cases t : Trial.region e (F α) i
  · simp only [Trial.read,t,if_true,readout,notMem_empty,if_false,Pi.smul_apply,
      smul_eq_mul,column,mulVec,dotProduct]
    rw [Finset.sum_eq_single (inr (right α)),mul_comm]
    · intro j _ g; rw [u _ g,mul_zero]
    simp
  simp [Trial.read,t,h i t]

theorem transfer (d : Regular t F) (v : idle t e D F α)
    (r : Axis V) (w : n ≤ k) (p : n ≤ α.val) (h : insideRow e F α (column α G)) :
    insideRow e F α (column α (Pass.down (edited t r e D F) n w G)) := by
  induction n generalizing G with
  | zero => exact h
  | succ n ih =>
    rw [Pass.down,Function.comp_apply]
    apply ih _ (Nat.le_of_succ_le p)
    by_cases u : idle t e D F ⟨n,w⟩
    · have z : (⟨n,w⟩ : Fin k) < α := p
      rw [edited,keep_true u,lower_column d r e _ u.1 z.ne]
      exact remain d z h
    rw [edited,keep_false u]; exact h

theorem History.inverse (h : History z e D W o α.val)
    (a : Trial.Answers e F X D W) (d : Regular t F) (v : idle t e D F α)
    (r : Axis V) (w : n ≤ k) (p : n ≤ α.val) (g : insideRow e F α (column α G))
    {c : K} (q : W α = c • column α (Pass.down (edited t r e D F) n w G)) :
    Adapt.travel o.step (W α) n = c • column α G := by
  induction n generalizing G with
  | zero => exact q
  | succ n ih =>
    let β : Fin k := ⟨n,w⟩
    rw [Pass.down,Function.comp_apply] at q
    rw [Adapt.travel,Adapt.trace_step _ _ _ β]
    change (o.step β).act (Adapt.travel o.step (W α) n) = _
    have y : β < α := p
    by_cases u : idle t e D F β
    · rw [edited,keep_true u] at q
      have k := lower_column d r e G u.1 y.ne
      have l : insideRow e F α (column α (Pass.edit r e F β G)) := by
        rw [k]
        exact remain d y g
      rw [ih _ (Nat.le_of_succ_le p) l q,k]
      exact h.cancel (β:=β) p u _ _
    rw [edited,keep_false u,id_eq] at q
    rw [ih _ (Nat.le_of_succ_le p) g q]
    exact h.skip (β:=β) a d p y v u g _

end
end FastLDMI.Tier.Forced
