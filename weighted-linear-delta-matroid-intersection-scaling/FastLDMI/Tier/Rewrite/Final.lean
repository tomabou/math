import FastLDMI.Tier.Rewrite.Value

/-! # Correctness of a committed root change -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional Numeric Scaling Traverse
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}


def Exposed (x : Traverse.State (Axes T I) K) (C : Finset I) :=
  ∀ i ∈ C, ¬folded (x.nodes (x.m (inr (inl i))))

theorem Exposed.unmarked (y : Exposed x C) (P : Book (Axes T I) K) : Unmarked (remark P C) x := by
  rintro (i | i | i) b
  · exact id
  · exact fun t => y i t b
  exact id

def Certified (A : Mat (Axes T I) K) (c : Record I) (U : Finset T) (p : T → ℤ)
    (w : I → ℤ) (Y : Bin (Axes T I) K) (u : Store (Axes T I) K) :=
  ∃ P M, Seat A c U p w P u.toBed M ∧ Cache P Y All u M

def corrected (c : Record I) (C : Finset I) (t : Finset T) (p : T → ℤ) (w : I → ℤ)
    (x : Traverse.State (Axes T I) K) (D : Finset (Axes T I)) :=
  stamped c C (hits (physical x D)) t p w

theorem corrected_value (c : Record I) (C : Finset I) (t : Finset T) (p : T → ℤ)
    (w : I → ℤ) (x : Traverse.State (Axes T I) K) (D : Finset (Axes T I)) :
    let y := corrected c C t p w x D
    2*total w y.saved + y.offset = 2*total w c.saved + c.offset + 2*(∑ i ∈ t,p i) :=
  stamped_balance ..

namespace Live
variable [DecidableEq K] (h : Replay.Run z r e u₀.B X J v R)
include h

theorem certify (n : z.contact = Route.roots (z.stage 0))
    (a : Choice (z.stage 0) (pull e J) θ) (y : Exposed (z.stage 0) C)
    (f : z.stage k = beginFrom u₀ Z)
    (b : Seat A c U p w P u₀.toBed M) (l : Cache P Z All u₀ M)
    (s : t ⊆ U) (g : ∀ i : T, e (inl i) ∈ J ↔ i ∈ t) :
    Certified A (corrected c C t p w (z.stage 0) (pull e J)) (U \ t) p w
      (bin r (z.stage 0) θ (incoming e v))
      (rebuild r FastLDMI.mate (z.stage 0) e F v (pull e J) θ) := by
  have x : Witness P c U p w := b.input
  have t₁ := x.relabel C
  have w₀ := y.unmarked P
  let E := selection (remark P C) (z.stage 0) (pull e J)
  have z₀ : Witness E.book c U p w := t₁
  have v₀ (i : T) : Alone (z.stage k) (inl i) := by
    rw [f]; exact point_old l (by rw [x.mate]; rfl)
  obtain ⟨o,m⟩ := done h n a w₀ f (x.compatible C _ _) l
  have r₀ := all h n a w₀
  have t₀ : ∀ i, inl i ∈ E.pick ↔ i ∈ t := fun i =>
    (actual (v₀ i) _).trans ((mem_pull ..).trans (g i))
  have k₀ := support z₀ m.together t₀
  rw [←t₁.mate]
  refine ⟨_,_,seat b z₀ m k₀ ?_ (fun _ h => h) ?_ s
    (orient h r₀.toMarked E.pick b.orient),m.cache⟩
  · intro i n
    change (z.stage 0).q (inl i) = _
    rw [(alone (v₀ i) (Nat.zero_le k)).2,f]
    exact b.price i (s n)
  intro i r
  obtain ⟨v,u⟩ := mem_sdiff.mp r
  rw [r₀.price,single_value h (v₀ i) le_rfl,flipPrice,
    if_neg (mt ((mem_pull ..).trans (g i)).mp u),f]
  exact b.price i v


end Live

end
end FastLDMI.Tier.Rewrite
