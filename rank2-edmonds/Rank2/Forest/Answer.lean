import Rank2.Forest.Challenge
import Rank2.Online.Address
import Rank2.Forest.Recover

/-!
# Finishing a rank-two certificate
When a minor is requested, the two rows are already part of the
shared materialized strip. Exactly one scan over actual columns is
needed regardless of which probe led to the obstacle.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Challenge
open Internal Circuit Palette Component Bundle Code Run
open scoped Classical

variable {m p h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {x : A K} {g : Gauge K}
    {B U : Support m} {a : Challenge B p}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {q : Bank A (Line (count U)) (East m (Channel p))}

def lift (U : Support m) (i : Line m) (h : U i.1 = true) : Line (count U) :=
  (locate (points_cover U) _ h,i.2)

theorem lift_ok (U : Support m) (i : Line m) (h : U i.1 = true) :
    atLine (points U) (lift U i h) = i := by
  unfold lift atLine
  simp

def answer (U : Support m) (q : Bank A (Line (count U)) (East m (Channel p))) :
    (a : Challenge B p) → Inside a.needed U → Select A (Option (Fin p))
  | .pass, _ => .label none
  | .sealed _, _ => .label none
  | .pair i j d _ _, he =>
    let I := lift U i (he _ (by simp [needed,pairMask]))
    let J := lift U j (he _ (by simp [needed,pairMask]))
    let read := fun i c => q i (.inr (.inl c))
    Flow.first (fun f => Branch.nz
       (.sub (.mul (read I f) (read J d)) (.mul (read I d) (read J f))))
      (Online.ordered Finset.univ)

def work (p : ℕ) (a : Challenge B p) := if a.failed then p*23 else 0

theorem answered (hq : Delivers g q x ((Board.place C R v u).rightStrip (points U)) 4 h)
    (ha : ∃ z, a.Valid C R z) (he : Inside a.needed U) :
    Selects g (answer U q a he) x (a.Has R) (work p a) (4*h+7) := by
  cases a with
  | pass => exact Selects.label trivial
  | sealed s => exact Selects.label trivial
  | pair i j d hi hj =>
    obtain ⟨z,f,hf⟩ := ha
    have hv (i : Line m) (hi : U i.1 = true) (k : Fin p) :
        Gives g (q (lift U i hi) (.inr (.inl k))) x (R i k) 4 h := by
      have hh := hq (lift U i hi) (.inr (.inl k))
      change Gives g _ _ (R (atLine (points U) (lift U i hi)) k) _ _ at hh
      rw [lift_ok] at hh
      exact hh
    have h₁ := hv i (he _ (by simp [needed,pairMask]))
    have h₂ := hv j (he _ (by simp [needed,pairMask]))
    have hs := Selects.first (F:=fun c => decide (minor2 (actual R c) (actual R d) i j ≠ 0))
      (l := (Online.ordered Finset.univ))
      (q := fun c => Branch.nz (.sub
        (.mul (q (lift U i (he _ (by simp [needed,pairMask]))) (.inr (.inl c)))
          (q (lift U j (he _ (by simp [needed,pairMask]))) (.inr (.inl d))))
        (.mul (q (lift U i (he _ (by simp [needed,pairMask]))) (.inr (.inl d)))
          (q (lift U j (he _ (by simp [needed,pairMask]))) (.inr (.inl c))))))
      (w := 22) (h := 4*h+7)
      (fun c _ => (Branch.nz_meets (((h₁ c).mul (h₂ d)).sub
        ((h₁ d).mul (h₂ c)))).weaken le_rfl (by omega))
    rw [Online.length_ordered,Finset.card_univ,Fintype.card_fin] at hs
    refine hs.change ?_
    rintro (_|t) ht
    · exact (of_decide_eq_false (ht f (by simp)) hf).elim
    · have hh := of_decide_eq_true ht.2
      exact hh

end Rank2.Forest.Challenge
