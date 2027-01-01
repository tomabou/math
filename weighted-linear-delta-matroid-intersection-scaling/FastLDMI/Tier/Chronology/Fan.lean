import FastLDMI.Tier.Chronology.Gather

/-! # One fan and positive growth after the last zero-length merge -/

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

theorem orient (o : Opens s a b P x L h l z N)
    (c : Clean P.mate τ) (d : Merges τ x.m) (r : Merges x.m τ) (u : IsUnit A.det)
    (X : Matrix V V K) :
    After P.mate X ⟨τ,(descend x h l z).q,A⟩
      (endPoint x (F (write x h l z) * A)) := by
  have e : Sectional.diagonal τ X = Sectional.diagonal x.m X := by
    ext i j
    by_cases t : τ i = τ j
    · rw [diagonal_in t,diagonal_in (d t)]
    rw [diagonal_out t,diagonal_out (show x.m i ≠ x.m j from fun p => t (r p))]
  have p := o.price.last
  have a : Alt (0:Matrix V V K) := ⟨fun _ => rfl,fun _ _ => neg_zero.symm⟩
  have v : Aligned x.m (0:Matrix V V K) := fun _ _ n => (n rfl).elim
  have g : Closed x.m (x.part h) := by intro i j t;unfold State.part;rw [t]
  have t := WeakPrice.Track.join c p d a (blank_between p v a) v (Respects.zero _ _)
    o.unit o.aligned_f o.stationary o.filtered
  simp only [After,endPoint,slab,Sectional.enter,e,sub_self,Table.inBasis,Matrix.mul_zero,
    Matrix.zero_mul,Matrix.mul_assoc,mul_nonsing_inv _ u,Matrix.mul_one]
  rw [o.adjusted]
  exact t.rise g o.opened.fixed o.link.ordinary o.link.positive.le

def final (T : Agenda V) (e : Traverse.Entry V K) (i : V) :=
  record T e.origin <| tick e.deck.group e.deck.q
    (Function.update T.last.rows e.origin i) (T.last.index+1)

variable {T₀ : Agenda V}

theorem rank_final (o : Opens s a b P x L h l z N) (T : Agenda V) (i : V) :
    rank (final T (write x h l z) i) = count x.m := rfl

theorem close (o : Opens s a b P x L h l z N)
    (p : Bridge s P.mate y X A (descend x h l z).m x.m h (descend x h l z).q)
    (d : Gathered s P.mate y X A (descend x h l z).m x.m h (descend x h l z).q b₀ T)
    (a : Strength s y.q (descend x h l z) A)
    (k : Kept b₀ b₁)
    (r : Assigned P.mate b₁ (final T (write x h l z) i).last
      (endPoint x (F (write x h l z) * A))) :
    Ledger s P.mate y X b₁ (final T (write x h l z) i)
      (endPoint x (F (write x h l z) * A)) := by
  have c := d.mid.clean p.first p.last p.real
  have v := orient o c d.mid.next d.last p.unit X
  exact d.ledger.append k r rfl v ((o.strength a).drift o.opened.valid _)
    (fun _ => .inl fun _ y => d.last y)
end
end FastLDMI.Tier.Chronology
