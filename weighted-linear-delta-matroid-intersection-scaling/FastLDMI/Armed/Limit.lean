import FastLDMI.Armed.Tally

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Small Isle Tier.Sectional
variable [DecidableEq K] {τ : Twig V K} {t n : ℕ} {w z : ℤ}

def Target (t : ℕ) (P : Input V K) (D C : Finset V) (q : V → ℤ)
    (L : Matrix V V K) (steps : ℤ) :=
  ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    P.paired e (pull e D) → ∀ {r s}, Eyes P D e q L r s →
      ∀ {w z : ℤ}, w ≤ q (e r) → z ≤ q (e s) →
        steps + load C q w z ≤ 10*C.card + t*current q (e r) (e s) w z (fee P D e)

theorem current_nonneg (g : Eyes P D e q L r s) (k : P.paired e (pull e D))
    (a : (P.tile e q L).Safe) (u : w ≤ q (e r)) (v : z ≤ q (e s)) :
    0 ≤ current q (e r) (e s) w z (fee P D e) := by
  have d := g.nonneg a k
  unfold loss at d
  unfold current; omega

theorem small_target {g : ℤ} (a : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
    Span (inside C) e → (P.tile e q L).Safe) (d : g ≤ C.card) :
    Target t P D C q L g := by
  intro U _ _ e v k r s p w z r₀ s₀
  have := mul_nonneg (Int.natCast_nonneg t) (current_nonneg p k (a v) r₀ s₀)
  have := load_le C q w z
  omega

theorem captured (t : (C ∩ D) ⊆ part C m i) :
    part C m i ∩ D = C ∩ D ∧ Below C D m i := by
  refine ⟨Subset.antisymm (inter_subset_inter (smaller ..) (Subset.refl _)) ?_,?_⟩
  · intro j g; exact mem_inter.mpr ⟨t g,(mem_inter.mp g).2⟩
  exact fun j g h => (mem_part.mp (t (mem_inter.mpr ⟨g,h⟩))).2

theorem included (k : (C ∩ D) ⊆ part C x.m i) (u : (C ∩ D).Nonempty)
    (w : Surface P (inside C) x.toBed L) : i ∈ sons C x.m := by
  obtain ⟨j,t⟩ := u
  obtain ⟨g,q⟩ := mem_part.mp (k t)
  rw [← q]
  exact source w g

theorem lower (p : Alt P.mat) (u : (C ∩ D).Nonempty)
    (w : Surface P (inside C) x.toBed L) (t : ℕ)
    (margin : ℕ) (gap : ∀ i, margin + 6*(part C x.m i).card ≤ 6*C.card)
    (k : ∀ i ∈ sons C x.m, (part C x.m i ∩ D).Nonempty →
      Target t P D (part C x.m i) x.q L
        (tally (whole t (part C x.m i ∩ D)) (part C x.m i) i (x.nodes i))) :
    Target t P D C x.q L (total (whole t (C ∩ D)) C x + margin) := by
  intro U _ _ e v c r s f w₀ z₀ r₀ s₀
  by_cases g : ∃ i, C ∩ D ⊆ part C x.m i
  · obtain ⟨i,y⟩ := g
    obtain ⟨d,z⟩ := captured y
    have a := included y u w
    rw [whole_single y u a]

    obtain ⟨h,j,t₁,t₂,b₀⟩ := f.piece w v i z
    have e₁ : childIndex x.m e i h = e r := congrArg e t₁
    have e₂ : childIndex x.m e i j = e s := congrArg e t₂
    have h₀ := k i a (d.symm ▸ u) (child_span v x.m i) (child_legal v w c i) b₀
      (show w₀ ≤ _ from by rw [e₁]; exact r₀) (show z₀ ≤ _ from by rw [e₂]; exact s₀)
    rw [d,e₁,e₂,fee_piece v z] at h₀
    have t := load_trim (smaller C x.m i) x.q w₀ z₀
    have d := gap i
    omega
  rw [whole_total g]
  have := mul_nonneg (Int.natCast_nonneg t) (current_nonneg f c (ordinary w v p).toSafe r₀ s₀)
  have := load_le C x.q w₀ z₀
  have := gap (e r)
  omega


end
end FastLDMI.Armed
