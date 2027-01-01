import FastLDMI.Tier.Readings.Current

/-! # Appending the chronological joins, the fan and the price update -/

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

variable {b₂ b₃ : Desk V K}

def event (v : Axis V) (b : Desk V K) (e : Traverse.Entry V K) := do
  let a ← ref b.book
  let χ ← ref b.columns
  let t ← ref b.cuts
  let r ← ref e.item
  let s ← ref r.scope
  let h ← ref e.origin
  let k ← Chronology.gather v s h t
  let p ← ref a.pool
  Pulse.inspect p (fun _ => ref b) (refresh v e a χ k)

def gathered (v : Axis V) (b : Desk V K) (e : Traverse.Entry V K) :=
  (Chronology.gather v e.item.scope e.origin b.cuts).val

theorem event_val (v : Axis V) (e : Traverse.Entry V K) (c : b₂.book.pool = i::ds) :
    (event v b₂ e).val =
    value v e b₂.book b₂.columns (gathered v b₂ e) i ds := by
  simp only [event,bind_val,ref_val,c,Pulse.inspect,refresh_val,gathered]

theorem event_time (v : Axis V) (e : Traverse.Entry V K) (c : b₂.book.pool = i::ds) :
    (event v b₂ e).time =
    (Chronology.gather v e.item.scope e.origin b₂.cuts).time +
      (refresh v e b₂.book b₂.columns (gathered v b₂ e) i ds).time + 19 := by
  simp only [event,bind_time,ref_val,ref_time,c,Pulse.inspect,gathered];omega

variable (u₁ : Current s P y M es (descend x h l z) (splice x.m h L N) A X b₂)
  (o : Opens s a b P x L h l z N)
  (w₀ : Traverse.Valid (policy s) (descend x h l z) n R)
include u₁ o w₀

theorem advance (v : Axis V) :
    let e := write x h l z
    Current s P y M (es++[e]) x L (F e * A) (extra A e X) (event v b₂ e).val := by
  obtain ⟨i,ds,r⟩ := spare u₁ o
  obtain ⟨d,t⟩ := gather u₁ o w₀ v
  have b := new_bridge o w₀ u₁.summary
  have u := u₁.summary
  let e := write x h l z
  let T := gathered v b₂ e
  dsimp only
  rw [event_val _ _ r]
  refine ⟨o.advance w₀ u,?_,u₁.sparse.next o u.track.aligned,?_,enough u₁ o r,?_⟩
  · refine Chronology.close o b d u.strength (write_kept r e.origin _) ?_
    refine assigned d.ledger.last r u₁.nodup e ?_
    intro j k
    exact fresh_val d.ledger.last u₁.sparse o k u.track.aligned
  · have a := u₁.nodup
    rw [r,List.nodup_cons] at a
    exact a.2
  change T.choices.length+1+_ ≤ _
  change T.choices.length + _ ≤ _ at t
  rw [List.length_append,List.length_singleton]
  omega
end
end FastLDMI.Tier.Readings
