import FastLDMI.Arbor.Direct

/-!
# Price table on an arbitrary indexed region

A physical choice is a union of complete, non-singleton pairs. Only
the sums on legal sets matter for leaf fees.
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section

structure Input (V K : Type) where
  mate : V → V
  pay : V → ℤ
  mat : Matrix V V K

namespace Input
variable {V U I K : Type} [Field K]
  [Fintype U] [DecidableEq U] [Fintype I] [DecidableEq I]
  (P : Input V K) (e : U → V) (q : V → ℤ) (L : Matrix V V K)

def paired (J : Finset U) := ∀ i ∈ J, ∃ j ∈ J, e j = P.mate (e i) ∧ i ≠ j

def tile : Table U K where
  legal := P.paired e
  fee := cost (P.pay ∘ e)
  q := q ∘ e
  map := screen (L.submatrix e e) (P.mat.submatrix e e)

def pieces (g : U → I) : Table.Tables g K :=
  fun i => P.tile (fun j : Part g i => e j.val) q L

omit [Fintype I] in
theorem paired_cut (g : U → I) (s : ∀ i j, e j = P.mate (e i) → g i = g j)
    (J : Finset U) : P.paired e J ↔ ∀ i, (P.pieces e q L g i).legal (cut g i J) := by
  constructor
  · intro v a i p
    obtain ⟨j,y,m,d⟩ := v _ (mem_cut g |>.mp p)
    have t : g j = a := (s _ _ m).symm.trans i.property
    exact ⟨⟨j,t⟩,(mem_cut g).mpr y,m,fun u => d (congrArg Subtype.val u)⟩
  intro v x j
  obtain ⟨y,h,k,d⟩ := v (g x) ⟨x,rfl⟩ ((mem_cut g).mpr j)
  exact ⟨_,(mem_cut g).mp h,k,fun t => d (Subtype.ext t)⟩

theorem join_pay (g : U → I) (J : Finset U) :
    (Table.join g (P.pieces e q L g)).fee J = cost (P.pay ∘ e) J := by
  classical
  have a (J : Finset U) (f : U → ℤ) :
      cost f J = ∑ j, if j ∈ J then f j else 0 := by
    rw [cost,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [a,Bundle.sum g (fun j => if j ∈ J then (P.pay ∘ e) j else 0)]
  apply sum_congr rfl
  intro i _
  change cost _ _ = _
  simp only [cost,atV,Function.comp_apply,cut,sum_filter]

theorem join_price (g : U → I) :
    (Table.join g (P.pieces e q L g)).q = q ∘ e := rfl

theorem join_tile (g : U → I) (s : ∀ i j, e j = P.mate (e i) → g i = g j)
    (l : LocalTo g (L.submatrix e e)) (u : IsUnit (L.submatrix e e).det)
    {B : Matrix V V K} (b : B.submatrix e e =
      exterior g (L.submatrix e e) (P.mat.submatrix e e)) :
    (Table.join g (P.pieces e q L g)).act (slide (B.submatrix e e)) = P.tile e q L := by
  have le : (Table.join g (P.pieces e q L g)).legal = P.paired e :=
    funext fun J => propext (P.paired_cut e q L g s J).symm
  have pe := funext (P.join_pay e q L g)
  have he : slide (B.submatrix e e) * (Table.join g (P.pieces e q L g)).map =
      (P.tile e q L).map := by rw [b]; exact l.screen_join u _
  change Table.mk _ _ _ _ = _
  rw [le,pe,he]; rfl

theorem rise (h : U) (l : ℤ) {r : V → ℤ} (t : r ∘ e = grow (q ∘ e) h l) :
    (P.tile e q L).rise h l = P.tile e r L := by simp [tile,Table.rise,t]

theorem update {M : Matrix V V K} {D : Matrix U U K}
    (b : M.submatrix e e = D * L.submatrix e e) :
    (P.tile e q L).act (basis D) = P.tile e q M := by
  simp only [tile,Table.act,screen,b,← Matrix.mul_assoc,basis_mul]

end Input
end
end FastLDMI.Arbor
