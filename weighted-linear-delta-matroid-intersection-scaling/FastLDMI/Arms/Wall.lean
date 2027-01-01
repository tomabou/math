import FastLDMI.Arms.Connect

/-! # Vanishing of the alternating determinant on a family of local
hyperplanes, and persistence on crossing the first component. -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms
open Portal

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u q : Finset V} {f g a b x y : V → K}
    {X A : Site V K} {L M P : List (Site V K)} {p : Portal V K}

def Wall (p : Portal V K) (L : List (Site V K)) :=
  ∀ X ∈ L, ∀ Y ∈ L, ∀ x y, X.inside x → Y.inside y → p.det x y = 0

theorem wall_of_ratio (c : Clean h B s) (y : V → K)
    (m : ∀ Y ∈ L, ∀ r, ¬Y.off r → hit h B s f r)
    (n : p.F y ≠ 0) (e : ∀ t, Packet h s t → p.det (echo B t f) y = 0) :
    Wall p L := by
  intro X j Y i v w z l
  exact p.parallel v w y (extend_cover c (m _ j) (p.left y) e _ z)
    (extend_cover c (m _ i) (p.left y) e _ l) n

theorem Wall.next (w : Wall p (X :: L)) (c : Clean h B X.zone) :
    Wall (p.advance h B X) L := by
  intro Y i Z j v r a b
  refine advance_zero.mpr ⟨w _ (.tail _ i) _ (.tail _ j) v r a b,fun q t => ?_⟩
  have k := t.inside c
  rw [wedge_det,w _ (.head _) _ (.tail _ j) _ _ k b,
    w _ (.head _) _ (.tail _ i) _ _ k a,mul_zero,mul_zero,sub_zero]

theorem Wall.later (w : Wall p (P ++ L))
    (c : ∀ X ∈ P, Clean h B X.zone) : Wall (p.process h B P) L := by
  induction P generalizing p with
  | nil => exact w
  | cons X P ih => exact ih (w.next (c _ (.head _))) (fun _ m => c _ (.tail _ m))

theorem Wall.small (p : Portal V K) (c : Clean h B X.zone) (u : X.Active h B)
    (m : X.zone.card ≤ 2) : Wall p [X] := by
  obtain ⟨j,d,v⟩ := c.binary.only_pair c.whole u.mem m
  let t := Star.unitVec K j - X.normal j • Star.unitVec K X.pivot
  have eq (x) (n : X.inside x) : x = x j • t := by
    have r := n.2
    rw [dotProduct,← sum_subset (subset_univ X.zone) (fun i _ yi => by rw [n.1 _ yi,mul_zero]),
      v,sum_pair (Ne.symm d),u.one,one_mul] at r
    ext i
    by_cases k : i = X.pivot
    · subst i
      simp [t,Ne.symm d,eq_neg_of_add_eq_zero_left r,mul_comm]
    by_cases l : i = j
    · subst i;simp [t,d]
    simp [n.1 i (by simp [v,k,l]),t,k,l]
  intro Y k Z l v w
  rw [List.mem_singleton.mp k,List.mem_singleton.mp l]
  intro a b
  rw [eq v a,eq w b,Portal.det]
  simp only [map_smul]
  simp only [Algebra.smul_def];ring

end FastLDMI.Arms
