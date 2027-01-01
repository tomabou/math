import FastLDMI.Crossing.Window

open Finset Matrix LDMI Sum
open scoped Matrix
namespace FastLDMI.Crossing
open Numeric.Entry Numeric.Entry.Cone Arbor Unroll
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {k : ℕ}
  {P : Input V K} {U Z : Finset V} {s : Fin k → Event V K}
  {a b : Fin k} {i j x y : V} {n : Fin (k+1)}


open Harvest
variable {m : Node k V → Node k V} {w : Unroll.Path P U s}

/-- One budget for every time slice and every price threshold. -/
def Width (s : Fin k → Event V K) (Z : Finset V) (b : Fin k → ℕ) :=
  ∀ (i : V) (p : ℤ) (l h : ℕ), l ≤ h → h ≤ k →
    (∀ a ∈ window s i l h, Mark s Z a) →
    (overlap s i p (window s i l h)).card ≤ 4 + 5 * ∑ a ∈ window s i l h, b a

variable {B : Matrix V V K}
namespace Pass
variable (r : Pass w Z m)
include r

theorem point (z : Stable P.mate Z) (v : Harvest.Closed w B)
    (i : V) (p : ℤ) (a : Fin k) (d : i ∈ (s a).scope → Mark s Z a) :
    (if i ∈ (s a).scope then hits s i p a - 5 * loss w m Z a else 0) ≤
      pot w m Z a.succ i p - pot w m Z a.castSucc i p := by
  split
  next u => have := r.catchup z v u (d u) p; omega
  next u => exact sub_nonneg.mpr (r.pot_off u p)

theorem bound (z : Stable P.mate Z) (v : Harvest.Closed w B)
    (i : V) (p : ℤ) (l h : ℕ) (t : l ≤ h) (e : h ≤ k)
    (d : ∀ a ∈ window s i l h, Mark s Z a) :
    ((overlap s i p (window s i l h)).card:ℤ) ≤
      4 + 5 * ∑ a ∈ window s i l h, loss w m Z a := by
  let g := fun n => pot w m Z n i p
  have u := interval_sum l h t e _ g (fun a x y =>
    r.point z v i p a (fun f => d a (mem_filter.mpr ⟨mem_univ _,x,y,f⟩)))
  have b : ∑ a ∈ window s i l h, (hits s i p a - 5 * loss w m Z a) ≤
      g ⟨h,by omega⟩ - g ⟨l,by omega⟩ := by
    rw [window,sum_filter]
    simpa only [and_assoc,ite_and] using u
  rw [sum_sub_distrib,hits_sum,← mul_sum] at b
  have y : g ⟨h,by omega⟩ ≤ 4 := (range_pot ..).2.1
  have x : 0 ≤ g ⟨l,by omega⟩ := (range_pot ..).1
  omega

theorem width (z : Stable P.mate Z) (v : Harvest.Closed w B) :
    Width s Z (fun a => (loss w m Z a).toNat) := by
  intro i p l h t e d
  have b := r.bound z v i p l h t e d
  apply Int.ofNat_le.mp
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
    Int.toNat_of_nonneg (r.loss_nonneg z v _)] using b

end Pass

theorem width {f : V → ℤ} {c : ℤ} (v : Harvest.Closed w B) (t : Separates P Z f c) :
    ∃ b : Fin k → ℕ, Width s Z b ∧ (∑ a, (b a:ℤ)) ≤ (∑ i ∈ Z, (w.x 0).q i) + Z.card := by
  obtain ⟨m,r⟩ := exists_pass w v.alt t
  refine ⟨_,r.width t.stable v,?_⟩
  simp only [Int.toNat_of_nonneg (r.loss_nonneg t.stable v _)]
  exact r.total v


end
end FastLDMI.Crossing
