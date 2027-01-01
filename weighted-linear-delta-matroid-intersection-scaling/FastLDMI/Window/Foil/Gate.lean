import FastLDMI.Window.Foil.Cut
import FastLDMI.Frontier.Linear

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Foil
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m d : V → V} {q : V → ℤ}
  {l t : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K}
/-- One eligible ordinary fork. All operations below are local on
the lower snapshot, whose other entries are unconstrained. -/
structure Gate (P : Book V K) (Y : Tier.Bin V K) (C : Finset V)
    (h : V) (l : ℤ) (f : V → K) (x o : Store V K) : Prop where
  skin : Skin P Y x
  left : h ∈ C
  label : ∀ i, i ∈ C ↔ x.m i = h
  ordinary : ¬ Tier.Pinned Y (· ∈ C) h
  fork : x.nodes h = .fork l f o.toBed o.nodes

def openB (x o : Store V K) (C : Finset V) (h : V) (f : V → K) :=
  let F := fan h (strip C f)
  Fᵀ * x.B * F + inside C o.B

def expose (x o : Store V K) (C : Finset V) (h : V) (f : V → K) :=
  (splitAt (plate x) C o).atB (openB x o C h f)

theorem congr_alt (a : Alt B) (F : Matrix V V K) : Alt (Fᵀ*B*F) := by
  apply Star.alt_of_quad
  intro v
  rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,
    transpose_transpose,Star.alternating a]

namespace Gate
variable (u : Gate P Y C h l f x o)
include u

theorem low : ∃ M N, Tier.Branch P (· ∈ C) h x.q M l f o.toBed N ∧
    Cache P Y (· ∈ C) o N := by
  obtain ⟨M,s⟩ := u.skin.stored h
  have a : clan x.m h = (· ∈ C) := by
    ext i; unfold clan; rw [(u.label h).mp u.left]; exact (u.label i).symm
  rw [a,(u.label h).mp u.left] at s
  exact ⟨M,s.regular u.fork u.ordinary⟩

theorem group : Aligned x.m (fan h (strip C f)) :=
  .confined (confine u.left supported) fun _ _ a b =>
    ((u.label _).mp a).trans ((u.label _).mp b).symm

theorem outside (a : i ∉ C) : x.m i ∉ C :=
  fun b => a ((u.label i).mpr ((u.skin.fixed i).symm.trans ((u.label _).mp b)))

theorem below (a : i ∈ C) : o.m i ∈ C := by
  obtain ⟨_,_,-,n⟩ := u.low
  exact n.internal a

theorem fixed (i : V) :
    (expose x o C h f).m ((expose x o C h f).m i) = (expose x o C h f).m i := by
  by_cases p : i ∈ C
  · obtain ⟨_,_,-,n⟩ := u.low
    simp only [expose,Plate.atB,splitAt,plate,if_pos p,if_pos (u.below p),n.fixed _ p]
  simp only [expose,Plate.atB,splitAt,plate,if_neg p,if_neg (u.outside p),u.skin.fixed]

theorem within (i : V) : (expose x o C h f).m i ∈ C ↔ i ∈ C := by
  by_cases p : i ∈ C
  · simp [expose,Plate.atB,splitAt,plate,p,u.below p]
  simp [expose,Plate.atB,splitAt,plate,p,u.outside p]

theorem closed : Closed (expose x o C h f).m (· ∈ C) := by
  intro i j n
  dsimp only; rw [←u.within i,←u.within j,n]

theorem alt (a : Alt x.B) : Alt (openB x o C h f) := by
  obtain ⟨_,_,-,n⟩ := u.low
  exact Frontier.alt_sum (congr_alt a _) (inside_alt n)

theorem free : ∀ i j, x.m i = x.m j →
    ((fan h (strip C f))ᵀ * x.B * fan h (strip C f)) i j = 0 := by
  have v : Tier.Sectional.diagonal x.m x.B = 0 := by
    ext i j
    by_cases t : x.m i = x.m j
    · rw [diagonal_in t,u.skin.bare i j t]; rfl
    exact diagonal_out t _
  intro i j h'
  rw [←diagonal_in h' ((fan h (strip C f))ᵀ*x.B*fan h (strip C f)),diagonal_right u.group,diagonal_left u.group.transpose,v,
    Matrix.mul_zero,Matrix.zero_mul]
  rfl

theorem lens : Lens (· ∈ C) o (expose x o C h f) := by
  refine ⟨fun _ p => if_pos p,fun _ p => if_pos p,fun _ p => if_pos p,?_⟩
  intro i j p r
  change openB x o C h f i j = _
  rw [openB,add_apply,u.free i j (((u.label _).mp p).trans ((u.label _).mp r).symm),
    zero_add,inside_get p r]

end Gate

end Foil

end
end FastLDMI.Gliding
