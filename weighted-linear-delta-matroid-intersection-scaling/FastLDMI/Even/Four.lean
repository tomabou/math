import FastLDMI.Even.Bilinear

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Even
open Star
noncomputable section

variable {I V K : Type} [Fintype I] [DecidableEq I] [Field K]
    [Fintype V] [DecidableEq V] {A : Mat I K} {S T U : Finset I}
    {x y h i : I} {d t u : Finset V} {p j : V} {l m n : ℕ}


open Pf

structure Fresh (S : Finset I) (x y h i : I) : Prop where
  x₀ : x ∉ S
  y₀ : y ∉ S
  h₀ : h ∉ S
  i₀ : i ∉ S
  xy : x ≠ y
  xh : x ≠ h
  xi : x ≠ i
  yh : y ≠ h
  yi : y ≠ i
  hi : h ≠ i

def pair (S : Finset I) (x y : I) := insert x (insert y S)
def four (S : Finset I) (x y h i : I) := insert x (insert y (pair S h i))

theorem four_term (a : Alt A) (f : Fresh S x y h i) (z : pf A (pair S h i) = 0) :
    let L := insert x S
    let R := insert y (pair S h i)
    factor K L R x * pf A S * pf A (four S x y h i) +
    factor K R L h * pf A (pair S y i) * pf A (pair S x h) +
    factor K R L i * pf A (pair S y h) * pf A (pair S x i) = 0 := by
  let L := insert x S
  let R := insert y (pair S h i)
  have b := alternate a (cof A L) (cof A R)
  obtain ⟨x₀,y₀,h₀,i₀,xy,xh,xi,yh,yi,hi⟩ := f
  have l : L \ R = {x} := by ext; simp only [L,R,pair,mem_sdiff,mem_insert,mem_singleton];grind
  have r : R \ L = {y,h,i} := by ext; simp only [L,R,pair,mem_sdiff,mem_insert,mem_singleton];grind
  have e : R.erase y = pair S h i := erase_insert (by simp [pair,yh,yi,y₀])
  have m : R.erase h = pair S y i := by
    ext;simp only [R,pair,mem_erase,mem_insert];grind
  have j : R.erase i = pair S y h := by
    ext;simp only [R,pair,mem_erase,mem_insert];grind
  rw [contraction a,contraction a,l,r,sum_singleton,sum_insert (by simp [yh,yi]),
    sum_insert (by simp [hi]),sum_singleton,e,z,m,j,show L.erase x = S from erase_insert x₀,
    show insert h L = pair S x h from insert_comm ..,
    show insert i L = pair S x i from insert_comm ..,mul_zero,zero_mul,zero_add] at b
  dsimp only
  rw [add_assoc]
  exact eq_neg_iff_add_eq_zero.mp b


end
end FastLDMI.Even
