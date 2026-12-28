import WeightedEdmonds.Model.Field
import WeightedEdmonds.Scaling.Updates

noncomputable section
namespace Fast
open Cost WScaling.Polynomial WScaling.Interface

variable {K : Type} [Field K]

def baseNodes (H : K → ℕ) (k : Type) [Field k] [Work H k] (d : ℕ) : Nodes d k :=
  ⟨fun i => grid H i.val,fun _ _ h => Fin.ext (grid_inj H k h)⟩

end Fast

end

noncomputable section
namespace Fast
open Cost WScaling WScaling.Interface WScaling.Polynomial MvPolynomial

variable {k : Type} [Field k] {d : ℕ}

def seen {n m : ℕ} (g : Poly n k) (p : Weight n) (s : State n k)
    (d : ℕ) (i : Fin n) (e : ℤ) (L : Fin m → Fin n → k) (a : Fin (d+1)) :=
  ∃ j, eval (L j) (intermediate g p s d i e a.val) ≠ 0

theorem first_loss {n m : ℕ} {g : Poly n k} {p : Weight n} {s : State n k}
    (hd : ∀ i, degreeOf i g ≤ d) (hs : Valid (terms g) p s)
    {i : Fin n} {e : ℤ} (hl : Legal d s (.digit i e))
    {L : Fin m → Fin n → k}
    (hit : ∃ j, eval (L j) (normalized (change p i e) (step d i e s).mu g 0) ≠ 0) :
    (first (d+1) (seen g p s d i e L) : ℤ) = loss d i e s := by
  have hb := loss_bounds i hs (terms_bounded hd) ⟨hl.1,hl.2.1⟩ hl.2.2.1
  let a : Fin (d+1) := ⟨(loss d i e s).toNat, by omega⟩
  have he : (a.val : ℤ) = loss d i e s := Int.toNat_of_nonneg hb.1
  have hh : seen g p s d i e L a := by
    obtain ⟨j,hj⟩ := hit
    refine ⟨j,?_⟩
    rw [corrected_eq,add_zero] at hj
    rwa [he]
  have hmin := first_min a hh
  obtain ⟨j,hj⟩ := first_ok (hmin.trans_lt a.isLt)
  have ho := loss_is_order i hs (terms_bounded hd) ⟨hl.1,hl.2.1⟩ hl.2.2.1
  apply le_antisymm (by omega)
  by_contra! hlt
  exact hj (by rw [ho.1 _ hlt,map_zero])

end Fast

end
