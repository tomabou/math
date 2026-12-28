import WeightedEdmonds.Model.FieldBounds
import WeightedEdmonds.Model.Table

/-
The common scheduling interface. A problem contains no runtime
callbacks. F, the target support and the center predicates may be
used in proofs only. Height and effective computation requirements
are imposed separately on families of such problems.
-/

noncomputable section
namespace RCost
open WScaling WScaling.Polynomial Cost
variable {n a d h : ℕ} {k K : Type} [Field k]

def pack (enc : k → Val K) (b : Snapshot n a d k) : Val K :=
  .pair (.int b.mu) (.pair (.nat b.prec)
    (.pair (.vec n fun i => enc (b.center i)) (Cost.Sparse.pack enc b.table)))

structure Problem (d : ℕ) (k : Type) [Field k] where
  n : ℕ
  h : ℕ
  F : Poly n k
  target : Weight n
  small : narrow h target
  bounded : Bounded (terms F) d
  nonempty : terms F ≠ []
  good : ℕ → Weight n → State n k → (Fin n → k) → Prop
  promote : ∀ r p s θ, Valid (terms F) p s → Legal d s .twice →
    good (r+1) p s θ → good r (afterOp p .twice) (double s) θ

namespace Problem
variable (q : Problem d k) (a : ℕ) (enc : k → Val K)

def code (p : Weight q.n) (s : State q.n k) (θ : Fin q.n → k) :=
  pack enc (view a d q.F p s θ)

def start := initial (budget q.n d) (terms q.F)

def Here (ops : List (WScaling.Op q.n)) (z : Val K) :=
  ∃ p s θ, Path (terms q.F) d q.h q.target ops p s ∧ q.good (doubles ops) p s θ ∧
    z = q.code a enc p s θ

def boundary (j : ℕ) := outer q.h q.target j
def inside (j i : ℕ) := inner q.h q.target j i

theorem begin_ok {θ : Fin q.n → k} (hg : q.good q.h (fun _ => 0) q.start θ) :
    q.Here a enc (q.boundary 0) (q.code a enc (fun _ => 0) q.start θ) := by
  have he : doubles (q.boundary 0) = q.h := doubles_plan _ _
  exact ⟨_,_,θ,Path.start q.small q.bounded q.nonempty,he.symm ▸ hg,rfl⟩

theorem end_ok {z : Val K} (hz : q.Here a enc (q.boundary q.h) z) :
    IsMin (terms q.F) q.target z.fst.asZ := by
  obtain ⟨p,s,θ,hp,_,rfl⟩ := hz
  rw [boundary,outer_end] at hp
  exact hp.end_min

theorem twice_ok {p : Weight q.n} {s : State q.n k} {θ : Fin q.n → k} {j : ℕ}
    (hj : j < q.h)
    (hp : Path (terms q.F) d q.h q.target (q.boundary j) p s)
    (hg : q.good (doubles (q.boundary j)) p s θ) :
    q.Here a enc (q.inside j 0) (pack enc (twice (view a d q.F p s θ))) := by
  rw [boundary,outer_step _ hj] at hp hg
  rw [doubles] at hg
  rw [twice_view]
  exact ⟨_,_,θ,hp.advance q.bounded,q.promote _ _ _ _ hp.valid hp.legal hg,rfl⟩

end Problem
end RCost

end

noncomputable section
namespace RCost
open WScaling WScaling.Polynomial

structure Policy {k : Type} [Field k] {n : ℕ} (d : ℕ) (F : Poly n k) where
  good : ℕ → Weight n → State n k → (Fin n → k) → Prop
  promote : ∀ r p s θ, Valid (terms F) p s → Legal d s .twice →
    good (r+1) p s θ → good r (afterOp p .twice) (double s) θ

variable {d : ℕ} {k : Type} [Field k]

def job {n m : ℕ} (hd : 1 ≤ d) (C : Square m k) (A : Fin n → Square m k)
    (ha : ∀ i, (A i).rank ≤ d) (w : Weight n) (h : ℕ) (hw : narrow h w)
    (π : Policy d (pencil C (augment A)).det) : Problem d k where
  n := n+m*m
  h := rounds m h
  F := (pencil C (augment A)).det
  target := target w (m*m) m
  small := target_small _ _ hw
  bounded := terms_bounded fun i => (auxiliary_degree C A ha i).trans (max_le hd le_rfl)
  nonempty := fun he => augmented_nonzero C A ((terms_nil _).mp he)
  good := π.good
  promote := π.promote

end RCost

end

noncomputable section
namespace RCost
open Cost WScaling WScaling.Polynomial

variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]

theorem augment_bound {n m B : ℕ} {A : Fin n → Square m k}
    (hb : 2 ≤ B) (ha : ∀ l i j, hgt H (A l i j) ≤ B) :
    ∀ l i j, hgt H (augment A l i j) ≤ B := by
  intro l i j
  cases l using Fin.addCases with
  | left l =>
    simp only [augment,appendFun,Fin.addCases_left]
    exact ha l i j
  | right l =>
    simp only [augment,appendFun,Fin.addCases_right,unitCoeff,Matrix.of_apply]
    split
    · exact (hgt_one H k).trans hb
    · exact (hgt_zero H k).trans hb

end RCost

end

/-
Uniform height for sparse table cells and mixed observations over
any working field. A common denominator covers the complete affine
pencil and the center at the current query. The bound is oblivious
to the current t-precision and all cancellations.
-/

noncomputable section
namespace RCost
open Cost WScaling WScaling.Polynomial
open Expansion

def clearBound (n m B : ℕ) := 2 + ((n+1)*(m*m)+n)*B

def heightBound (n m B : ℕ) :=
  let b := clearBound n m B
  numBound n m b + ((2+m*b)+(2+m*b))

variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]
    {n m B : ℕ} {D : Square m k} {A : Fin n → Square m k} {θ : Fin n → k}

theorem clear (hd : ∀ i j, hgt H (D i j) ≤ B) (ha : ∀ l i j, hgt H (A l i j) ≤ B)
    (hθ : ∀ i, hgt H (θ i) ≤ B) :
    ∃ z : k, z ≠ 0 ∧ Cleared H (clearBound n m B) z D A θ := by
  let v : ((Option (Fin n) × Fin m × Fin m) ⊕ Fin n) → k :=
    Sum.elim (fun e => select D A e.1 e.2.1 e.2.2) θ
  have hv (e) : hgt H (v e) ≤ B := by
    rcases e with (⟨_|l,i,j⟩|i)
    · exact hd i j
    · exact ha l i j
    · exact hθ i
  obtain ⟨z,hz,hn,hm,hv⟩ := hgt_clear H v hv
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at hm hv
  refine ⟨z,hn,Nat.le_add_right _ _,⟨hz,hm⟩,?_,?_⟩
  · intro e i j
    exact ⟨(hv (.inl (e,i,j))).1,(hv (.inl (e,i,j))).2⟩
  · intro i
    exact ⟨(hv (.inr i)).1,(hv (.inr i)).2⟩

theorem lane_bound (hd : ∀ i j, hgt H (D i j) ≤ B)
    (ha : ∀ l i j, hgt H (A l i j) ≤ B) (hθ : ∀ i, hgt H (θ i) ≤ B)
    (p : Weight n) (μ j : ℤ) (β : Mon n) :
    hgt H (lane p μ j θ β (pencil D A).det) ≤ heightBound n m B := by
  obtain ⟨z,hn,hz⟩ := clear hd ha hθ
  have hu := numerator hz p μ j β
  have hv := hz.common.power m
  have he : z^m*z^m ≠ 0 := mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hn)
  have hf := (hgt_div H _ _).trans (Nat.add_le_add hu.small (hv.mul hv).small)
  rw [mul_div_cancel_left₀ _ he] at hf
  exact hf

theorem cell_bound (hd : ∀ i j, hgt H (D i j) ≤ B)
    (ha : ∀ l i j, hgt H (A l i j) ≤ B) (hθ : ∀ i, hgt H (θ i) ≤ B)
    (a d : ℕ) (p : Weight n) (s : State n k) (j : Fin s.prec.toNat)
    (α : Cost.Sparse.Row a d n) :
    hgt H ((view a d (pencil D A).det p s θ).table j α) ≤ heightBound n m B :=
  lane_bound hd ha hθ p s.mu j.val (WSlope.box (Fin n) d α.val)

end RCost

end

noncomputable section
namespace RCost
open Cost WScaling WScaling.Polynomial

variable {K k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k]
    {a d : ℕ}

def cap (n d : ℕ) := 2*(n*d+1)

theorem cap_le {n d : ℕ} {u : ℤ} (h : u ≤ 2*budget n d) : u.toNat ≤ cap n d := by
  unfold cap
  unfold budget at h
  exact Int.toNat_le.mpr (by simp; omega)

def stateWidth (n h d b u : ℕ) :=
  max (nb (d+1)+quota n h+2)
    (max (nb (cap n d)) (max (max (nb n) b) (Cost.Sparse.bound n (cap n d) d u)))

theorem state_width {n h b u : ℕ} {F : Poly n k} {v p : Weight n}
    {ops : List (WScaling.Op n)} {s : State n k} {θ : Fin n → k}
    (hp : Path (terms F) d h v ops p s) (hc : ∀ i, hgt H (θ i) ≤ b)
    (ht : ∀ i α, hgt H ((view a d F p s θ).table i α) ≤ u) :
    (pack (enc H) (view a d F p s θ)).height H ≤ stateWidth n h d b u := by
  have hP := nb_mono (cap_le hp.precision.2)
  have hvec := Cost.Sparse.height_vec (f := fun i => enc H (θ i))
    (fun i => (height_enc H _).trans (hc i))
  have hT := Cost.Sparse.height_pack (enc H) (view a d F p s θ).table
    (fun i α => (height_enc H _).trans (ht i α))
  exact max_le_max (register_width hp) (max_le_max hP (max_le_max hvec
    (hT.trans (max_le_max le_rfl (max_le_max le_rfl (max_le_max hP le_rfl))))))

end RCost

end
