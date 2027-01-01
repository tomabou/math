import FastLDMI.Even.Extra

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}

open MvPolynomial
variable {a b z : MvPolynomial V K} {c : K}

open Sum
variable {D : Mat (Axes I V) K} {R : Finset (Axes I V)} {s : Finset V}


open Pf
theorem insert_vars (h : a.vars ⊆ s) (g : b.vars ⊆ s) (c : K) (p : V) :
    (a+X p*(C c*b)).vars ⊆ insert p s := by
  refine (vars_add_subset _ _).trans (union_subset (h.trans (subset_insert _ _)) ?_)
  refine (vars_mul _ _).trans (union_subset (by simp) ?_)
  refine ((vars_mul _ _).trans (union_subset ?_ g)).trans (subset_insert _ _)
  simp

def mark (D : Mat (Axes I V) K) (R : Finset (Axes I V)) (d s : Finset V)
    (a : MvPolynomial V K) :=
  Generic.embed V K a = pf (expanded D s) (R ∪ pool I d) ∧ a.vars ⊆ s ∧
  a.totalDegree ≤ d.card ∧ ∀ l, reaches d.card l a ↔ hit D R d s l

theorem start (g : Alt D) (R : Finset (Axes I V)) (d : Finset V) :
    mark D R d ∅ (C (pf D (R ∪ pool I d))) := by
  refine ⟨?_,by simp,by simp,fun l => ?_⟩
  · rw [expanded,shift_empty,←pf_map _ g];rfl
  rw [hit_empty,regular_iff g,reaches,totalDegree_C,zero_add,C_ne_zero]
  exact and_comm

theorem step (g : Alt D) (z : Disjoint R (pool I d)) (m₀ : p ∈ d) (y : p ∉ s)
    (k : mark D R d s a) (o : mark D R (d.erase p) s b) :
    ∃ c, mark D R d (insert p s) (a+X p*(C c*b)) := by
  let U := R ∪ pool I d
  let x : Axes I V := inr (inl p)
  let r : Axes I V := inr (inr p)
  let c := sign K U x * sign K (U.erase x) r
  have e : c ≠ 0 := mul_ne_zero (sign_ne_zero _ _) (sign_ne_zero _ _)
  have j : d.card = (d.erase p).card+1 := (card_erase_add_one m₀).symm
  refine ⟨c,?_,insert_vars k.2.1 o.2.1 _ _,?_,?_⟩
  · simp only [map_add,map_mul,k.1,o.1]
    have q : Generic.embed V K (C c) = sign (Generic.Fn V K) U x *
        sign (Generic.Fn V K) (U.erase x) r := by
      change Generic.incl V K c = _
      unfold c
      rw [map_mul,sign_map,sign_map]
    rw [q,←mul_assoc]
    exact (variation (plain_alt g) z m₀ y (Generic.X K)).symm
  · refine (totalDegree_add _ _).trans (max_le k.2.2.1 ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have := totalDegree_mul (C c) b
    rw [totalDegree_C] at this
    have := o.2.2.1
    omega
  intro l
  rw [split (fun t => y (k.2.1 t)),k.2.2.2,hit_insert m₀]
  congr 1
  rw [j,up,scale e,o.2.2.2]


end
end FastLDMI.Even
