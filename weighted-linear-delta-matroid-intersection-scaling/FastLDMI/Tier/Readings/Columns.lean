import FastLDMI.Tier.Chronology.Fan

/-! # Column lists of possible nonzero entries of the active basis -/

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

structure Sparse (es : List (Traverse.Entry V K)) (χ : V → List V) (A : Matrix V V K) : Prop where
  complete : ∀ i j, A i j ≠ 0 → i ∈ χ j
  unique : ∀ j, (χ j).Nodup
  size : ∀ j, (χ j).length ≤ Stream.visits es j + 1

theorem start (V K : Type) [Fintype V] [DecidableEq V] [Field K] :
    Sparse ([] : List (Traverse.Entry V K)) (fun i => [i]) (1:Matrix V V K) := by
  refine ⟨?_,fun _ => List.nodup_singleton _,fun _ => le_rfl⟩
  intro i j n
  exact List.mem_singleton.mpr (by_contra fun p => n (by rw [one_apply,if_neg p]))

def insertRow (h : V) (ds : List V) := h::ds.filter (fun i => decide (i ≠ h))

theorem old (a : i ∈ ds) (h : V) : i ∈ insertRow h ds := by
  by_cases e : i = h <;> simp [insertRow,a,e]

theorem insertRow_nodup (d : ds.Nodup) (h : V) : (insertRow h ds).Nodup :=
  List.nodup_cons.mpr ⟨by simp,d.filter _⟩

theorem insertRow_length (h : V) (ds : List V) : (insertRow h ds).length ≤ ds.length + 1 :=
  Nat.succ_le_succ (List.length_filter_le ..)

def expand (χ : V → List V) (u : Traverse.Entry V K) (i : V) :=
  if i ∈ u.item.scope then insertRow u.origin (χ i) else χ i

theorem outside (o : Opens s a b P x L h l z N)
    (v : Aligned (descend x h l z).m A) (d : j ∉ (write x h l z).item.scope) :
    (F (write x h l z) * A) (write x h l z).origin j = 0 := by
  have w := o.aligned_f.mul (v.coarser o.finer)
  by_contra n
  exact d ((support ..).mpr ((w n).symm.trans ((congrArg x.m o.hub).trans o.opened.fixed)))

theorem Sparse.next (u : Sparse es χ A) (o : Opens s a b P x L h l z N)
    (v : Aligned (descend x h l z).m A) :
    let e := write x h l z
    Sparse (es++[e]) (expand χ e) (F e*A) := by
  dsimp only
  let e := write x h l z
  constructor
  · intro i j n
    by_cases r : i = e.origin
    · subst i
      have t : j ∈ e.item.scope := by_contra fun d => n (outside o v d)
      rw [expand,if_pos t]
      exact List.mem_cons_self
    rw [Matrix.mul_apply] at n
    have t : A i j ≠ 0 := by simpa [F,fan,Matrix.updateRow_ne r,one_apply,e] using n
    rw [expand]
    split
    · exact old (u.complete _ _ t) _
    exact u.complete _ _ t
  · intro i;rw [expand];split
    · exact insertRow_nodup (u.unique _) _
    exact u.unique _
  intro j
  have g := u.size j
  have r := insertRow_length e.origin (χ j)
  simp only [Stream.visits,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
    expand] at *
  split
  · exact r.trans (Nat.succ_le_succ g)
  simpa using g
end
end FastLDMI.Tier.Readings
