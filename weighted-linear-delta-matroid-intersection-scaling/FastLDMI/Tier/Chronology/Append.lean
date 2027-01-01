import FastLDMI.Tier.Chronology.Ledger

/-! # Adding a cut at the next old restoration step -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Chronology
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance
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

def record (T : Agenda V) (h : V) (r : Moment V) : Agenda V := ⟨r,⟨h,r⟩::T.choices⟩

theorem Binary.more (p : Balance.Binary E a g k) (e : Cut V) :
    Balance.Binary (e::E) a g k := by
  intro i
  obtain d|⟨t,c,u,m,y⟩ := p i
  · exact .inl d
  exact .inr ⟨t,List.mem_cons_of_mem _ c,u,m,y⟩

def extendTo (w : ℕ → Point V K) (n : ℕ) (G : Point V K) (i : ℕ) :=
  if i ≤ n then w i else G

theorem Ledger.append (d : Ledger s σ y X b₀ T G) (k : Kept b₀ b₁)
    (q : Assigned σ b₁ r H) (v : r.index = T.last.index+1)
    (p : After σ X G H) (l : Drift y.q H s)
    (j : Binary (⟨h,r⟩::T.choices) r.index G.m H.m) :
    Ledger s σ y X b₁ (record T h r) H := by
  obtain ⟨w,o,a,c,u,m,t,z⟩ := d.history
  have prev : Prefix (blank y) σ X G := a ▸ c _ le_rfl
  have next := after_prefix prev p
  let W := extendTo w T.last.index H
  have early (i : ℕ) (r : i ≤ T.last.index) : W i = w i := if_pos r
  have final : W r.index = H := if_neg (by omega)
  refine ⟨q,?_,W,(early _ (Nat.zero_le _)).trans o,final,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨e,d,a,b⟩ := d.leaves i
    exact ⟨e,List.mem_cons_of_mem _ d,a,b⟩
  · intro i e
    change i ≤ r.index at e
    by_cases b : i ≤ T.last.index
    · rw [early i b];exact c i b
    rw [show i = r.index by omega,final];exact next
  · intro i e
    change i ≤ r.index at e
    by_cases b : i ≤ T.last.index
    · rw [early i b];exact u i b
    rw [show i = r.index by omega,final];exact l
  · intro i j l₁ l₂
    change j ≤ r.index at l₂
    by_cases b : j ≤ T.last.index
    · rw [early j b,early i (l₁.trans b)]
      exact m i j l₁ b
    rw [show j = r.index by omega,final]
    by_cases e : i ≤ T.last.index
    · rw [early i e]
      have d₀ := m _ _ e le_rfl
      rw [a] at d₀
      exact after_trans d₀ p (WeakPrice.Track.unit prev)
    rw [show i = r.index by omega,final]
    exact after_refl (WeakPrice.Track.last next) l.unit X
  · intro e n
    change _ ≤ r.index ∧ _
    rcases List.mem_cons.mp n with rfl|m
    · exact ⟨le_rfl,final.symm ▸ q⟩
    obtain ⟨c,y⟩ := t _ m
    rw [early _ c]
    exact ⟨by omega,y.next k⟩
  intro n d
  change n+1 ≤ r.index at d
  by_cases e : n+1 ≤ T.last.index
  · rw [early _ e,early n (by omega)]
    exact Binary.more (z _ e) _
  rw [show n+1 = r.index by omega,final,show n = T.last.index by omega,early _ le_rfl,a]
  exact j
end
end FastLDMI.Tier.Chronology
