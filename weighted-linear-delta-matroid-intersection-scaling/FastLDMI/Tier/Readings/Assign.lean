import FastLDMI.Tier.Readings.Cost

/-! # Issuing a new immutable row under a fresh identifier -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

def save (b : Booklet V K) (i h : V) (ds : List V) (f : V → K) : Booklet V K :=
  ⟨Matrix.of (Function.update (b.matrix : V → V → K) i f),ds,Function.update b.axis i h⟩

theorem write_kept (p : b₀.pool = i::ds) (h : V) (f : V → K) :
    Kept b₀ (save b₀ i h ds f) := by
  have t {j : V} (v : j ∉ b₀.pool) : j ≠ i ∧ j ∉ ds := by simpa [p] using v
  refine ⟨fun j v k => ?_,fun j v => Function.update_of_ne (t v).1 ..,
    fun _ v => (t v).2⟩
  simp only [save,of_apply,Function.update_of_ne (t v).1]

theorem copied (v : Assigned σ b₀ r G) (p : b₀.pool = i::ds)
    (e : Traverse.Entry V K) (j : V) (d : σ j ≠ j)
    (n : j ≠ e.origin) (k : V) (t : σ k ≠ k) (f : V → K) :
    (save b₀ i e.origin ds f).matrix (Function.update r.rows e.origin i j) k =
      (F e * G.A) j k := by
  rw [Function.update_of_ne n,(write_kept p _ _).stored _ (v.fixed _ d),
    v.rows _ d _ t]
  simp [F,fan,Matrix.mul_apply,updateRow_ne n,one_apply]

theorem assigned (v : Assigned σ b₀ T.last G) (p : b₀.pool = i::ds) (d : b₀.pool.Nodup)
    (e : Traverse.Entry V K) (w : ∀ j, σ j ≠ j → f j = (F e * G.A) e.origin j) :
    Assigned σ (save b₀ i e.origin ds f) (final T e i).last
      ⟨e.deck.group,e.deck.q,F e * G.A⟩ := by
  have t := write_kept p e.origin f
  have y := v.next t
  rw [p,List.nodup_cons] at d
  refine ⟨rfl,rfl,?_,?_,?_⟩
  · intro j s k r
    by_cases u : j = e.origin
    · subst j
      change (save _ _ _ _ _).matrix (Function.update T.last.rows e.origin i e.origin) k = _
      simp only [Function.update_self,save,of_apply,Function.update_self]
      exact w _ r
    exact copied v p e j s u k r f
  · intro j s
    change (Function.update b₀.axis i e.origin) (Function.update T.last.rows e.origin i j) = j
    by_cases u : j = e.origin
    · subst j;rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne u]
    exact y.owned j s
  intro j s
  change (Function.update T.last.rows e.origin i j) ∉ ds
  by_cases u : j = e.origin
  · subst j;rw [Function.update_self];exact d.1
  rw [Function.update_of_ne u]
  exact y.fixed j s
end
end FastLDMI.Tier.Readings
