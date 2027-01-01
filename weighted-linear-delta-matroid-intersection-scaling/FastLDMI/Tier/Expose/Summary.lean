import FastLDMI.Tier.Expose.Contacts

/-! # Combining assembled entries into a priced physical decomposition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


def product (es : List (Traverse.Entry V K)) : Polar.Change V K :=
  es.foldl (fun m e => arrow e * m) 1

structure Summary (s : ℕ) (P : Book V K) (y : Traverse.State V K) (M : Polar.Change V K)
    (es : List (Traverse.Entry V K)) (x : Traverse.State V K) (L : Polar.Change V K)
    (A X : Matrix V V K) : Prop where
  track : WeakPrice.Track P.mate y.m y.q x.m x.q A X
  strength : Strength s y.q x A
  alt : Alt X
  between : Between y.m X
  aligned : Aligned x.m X
  slack : WeakPrice.Slack y.q X (2*s)
  single : ∀ i, P.mate i = i → y.q i = x.q i
  law : L = WeakPrice.cast A X M
  action : product es = Polar.basis A * slide X

theorem empty (w : Traverse.Valid (policy s) y a b)
    (c : Cache P y.bank All (blank y) M) : Summary s P y M [] y M 1 0 := by
  refine ⟨.refl (WeakPrice.clean_cache c) _,steady w,⟨fun _ => rfl,fun _ _ => neg_zero.symm⟩,
    fun _ _ _ => rfl,fun _ _ n => (n rfl).elim,fun _ _ n => (n rfl).elim,fun _ _ => rfl,?_,?_⟩
  · simp [WeakPrice.cast]
  simp [product]

namespace Opens
variable (o : Opens s a b P x L h l z N)
include o

theorem finer : Merges (descend x h l z).m x.m := fun _ _ => o.opened.finer

theorem price :
    WeakPrice.Track P.mate (descend x h l z).m (descend x h l z).q x.m x.q
      (F (write x h l z)) (contact (write x h l z)) := by
  have t : Closed x.m (x.part h) := by intro i j e;unfold State.part;rw [e]
  have k := WeakPrice.clean_cache o.start
  have w := WeakPrice.Track.join (WeakPrice.clean_cache o.cache) k o.finer o.alt
      (WeakPrice.blank_between k (aligned_c ..) o.alt) (aligned_c ..) o.contacts
      o.unit o.aligned_f o.stationary o.filtered
  rw [o.adjusted]
  exact w.rise t o.opened.fixed o.link.ordinary o.link.positive.le

theorem action (r : IsUnit A.det) (X : Matrix V V K) :
    arrow (write x h l z) * (Polar.basis A * slide X) =
      Polar.basis (F (write x h l z) * A) *
        slide (Aᵀ * contact (write x h l z) * A + X) := by
  have t := WeakPrice.cast_mul r (F (write x h l z)) X (contact (write x h l z)) 1
  simp only [WeakPrice.cast,Matrix.mul_one] at t
  rw [arrow,fuse,Matrix.mul_assoc]
  exact t

theorem advance (w : Traverse.Valid (policy s) (descend x h l z) n R)
    (t : Summary s P y M es (descend x h l z) (splice x.m h L N) A X) :
    Summary s P y M (es ++ [write x h l z]) x L
      (F (write x h l z)*A) (Aᵀ*contact (write x h l z)*A + X) := by
  refine ⟨t.track.trans o.price,o.strength t.strength,next_alt o.alt t.alt _,
    next_between o.border t.track.aligned t.between t.track.merge,
    support_next (aligned_c ..) (t.track.aligned.coarser o.finer) (t.aligned.coarser o.finer),
    next_slack o.contacts t.strength t.slack w,?_,?_,?_⟩
  · intro i k
    exact (t.single _ k).trans (higher_q (fun d => o.link.ordinary i d k))
  · rw [o.map,t.law,← WeakPrice.cast_mul t.track.unit,arrow,fuse,Matrix.mul_assoc]
    rfl
  rw [product,List.foldl_append,List.foldl_cons,List.foldl_nil]
  change arrow _ * product es = _
  rw [t.action,o.action t.track.unit]

end Opens
end
end FastLDMI.Tier.Expose
