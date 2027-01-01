import FastLDMI.Window.Foil.Expose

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
def Plate.mask (p : Plate V K) (X : Matrix V V K) : Store V K :=
  p.atB (remainder p.m X)

def hide (w : Store V K) (C : Finset V) (k : V) (l : ℤ) (g : V → K)
    (X : Matrix V V K) :=
  (joinAt (plate w) C k l g (inside C w.B)).mask (Table.inBasis (fan k g) X)

structure Join (C : Finset V) (k : V) (g : V → K) (w : Store V K)
    (X : Matrix V V K) : Prop where
  member : k ∈ C
  closed : Closed w.m (· ∈ C)
  fixed : ∀ i, w.m (w.m i) = w.m i
  supported : ∀ i, g i ≠ 0 → i ∈ C
  raw : w.B = remainder w.m X

namespace Join
variable (a : Join C k g w X)
include a

theorem within (i : V) : w.m i ∈ C ↔ i ∈ C := a.closed (a.fixed _)

theorem label (l : ℤ) (i : V) : i ∈ C ↔ (hide w C k l g X).m i = k := by
  by_cases p : i ∈ C
  · exact iff_of_true p (if_pos p)
  have u : w.m i ≠ k := fun t => p ((a.within i).mp (t.symm ▸ a.member))
  simp [hide,joinAt,plate,Plate.mask,Plate.atB,p,u]

theorem merges (l : ℤ) : Merges w.m (hide w C k l g X).m := by
  intro i j n
  by_cases p : i ∈ C
  · rw [(a.label _ i).mp p,(a.label _ j).mp ((a.closed n).mp p)]
  have r : j ∉ C := mt (a.closed n).mpr p
  simp [hide,joinAt,plate,Plate.mask,Plate.atB,p,r,n]

theorem group (l : ℤ) : Aligned (hide w C k l g X).m (fan k g) :=
  .confined (confine a.member a.supported) fun _ _ p r =>
    ((a.label _ _).mp p).trans ((a.label _ _).mp r).symm

theorem splice (l : ℤ) : Splice (· ∈ C) k l g (hide w C k l g X) w := by
  refine ⟨⟨a.member,a.label l,fun i p => if_neg p,fun i p => if_neg (fun t : i=k => p (t.symm ▸ a.member)),
    fun i p => if_neg p,fun i p => if_pos p,a.closed,a.fixed,?_⟩,?_⟩
  · let y := hide w C k l g X
    change remainder y.m (Table.inBasis _ X) = remainder y.m (Table.inBasis _ w.B)
    exact (congrArg (fun M => remainder y.m (Table.inBasis (fan k g) M)) a.raw).trans
      (mask_sheet (a.merges l) (a.group l) X) |>.symm
  exact ⟨snapshot (plate w) C w.B,if_pos rfl,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ p r => inside_get p r _⟩

end Join

end Foil

end
end FastLDMI.Gliding
