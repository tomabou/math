import FastLDMI.Tier.Readings.Expand

/-! # Accounting for row reads by the actual number of column visits -/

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

open Scan.Machine.Code

theorem visit_total (ds : List V) (f : V → ℕ) :
    visits f ds = (ds.map f).sum + 4*ds.length := by
  induction ds with
  | nil => rfl
  | cons i l ih => rw [visits,List.map_cons,List.sum_cons,List.length_cons,ih];omega

omit [Fintype U] [DecidableEq U] in
theorem tab_time {p : V → Pulse U} (v : Axis V) (D : Finset V)
    (t : ∀ j, (p j).time ≤ 32+(if j ∈ D then (s+1)*28 else 0)) :
    (tab v p).time ≤ 4+v.len*36+D.card*((s+1)*28) := by
  have e : v.indices.toFinset = univ := by ext; simp [v.contains]
  have c := sum_le_sum (s:=univ) fun j _ => t j
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← sum_filter,
    show univ.filter (fun j => j ∈ D) = D by ext;simp,
    sum_const,nsmul_eq_mul,← v.length_eq] at c
  simp only [Pulse.tab,visit_total,←List.sum_toFinset _ v.nodup,e]
  unfold Axis.len at *
  simp only [Nat.cast_id] at c
  omega

theorem count_visits (d : Expose.Path s P y M es x L) (j : V) :
    x.depth j + (Stream.visits es j : ℤ) ≤ y.depth j := by
  induction d with
  | nil => simp [Stream.visits]
  | snoc _ o ih =>
    have t := o.link.positive
    simp only [Stream.visits,List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
      support,Traverse.descend] at ih ⊢
    split_ifs at * <;> omega

theorem bounded_visits (d : Expose.Path s P y M es x L) (j : V) :
    Stream.visits es j ≤ s := by
  have w : ∃ a b, Traverse.Valid (policy s) y a b := by
    induction d with
    | nil w _ => exact ⟨_,_,w⟩
    | snoc _ _ ih => exact ih
  have h := count_visits d j
  obtain ⟨a,b,z⟩ := w
  obtain ⟨_,_,t⟩ := d.valid
  have q := Expose.depth z j
  have y := t.nonneg j
  omega

def area (es : List (Traverse.Entry V K)) := (es.map fun e => e.item.scope.card).sum

theorem area_eq (es : List (Traverse.Entry V K)) : area es = ∑ j, Stream.visits es j := by
  induction es with
  | nil => simp [area,Stream.visits]
  | cons e es ih =>
    simp only [area,Stream.visits,List.map_cons,List.sum_cons,sum_add_distrib] at ih ⊢
    rw [ih]
    simp

theorem area_le (d : Expose.Path s P y M es x L) : area es ≤ Fintype.card V * s := by
  rw [area_eq]
  refine (sum_le_sum fun i _ => bounded_visits d i).trans_eq ?_
  simp
end
end FastLDMI.Tier.Readings
