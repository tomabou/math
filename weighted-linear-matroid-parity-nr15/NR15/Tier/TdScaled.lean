import NR15.Tier.TcWalk
import NR15.Tier.TbNext
import NR53.RepairTick
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}

def winding (v : Pile F) : Coil F :=
  (v.1, if v.1 = 0 then 0 else v.top.2.2.1)

def Coiled (x : Cabinet F) (j : Fin n) (s : State F) :=
  coil s = winding (piles n x j)

theorem Coiled.len (a : Coiled x j s) : (coil s).1 = (piles n x j).1 :=
  congrArg Prod.fst a

theorem Coiled.zero (a : Coiled x j s) (b : (coil s).1 = 0) : (coil s).2 = 0 := by
  rw [a.len] at b
  unfold Coiled at a
  simp [a,winding,b]

theorem Coiled.top (a : Coiled x j s) (b : 0 < (coil s).1) :
    (coil s).2 = (piles n x j).top.2.2.1 := by
  rw [a.len] at b
  unfold Coiled at a
  simp [a,winding,b.ne']

theorem chain (t : Twin R i j) :
    duo {k | R.ofAxis k = R.ofAxis i} i j := ⟨rfl,t.right,t.diff,t.only⟩

theorem small (t : Twin R i j) (z : Stacked R x P) (b : Tight n x) :
    Short (evalAt n x.1.1.1.2) (piles n x) {k | R.ofAxis k = R.ofAxis i} i := by
  have l := ((tight z.root.data).mp b) (R.ofAxis i)
  rw [t.left] at l
  exact l

theorem lengths (t : Twin R i j) (z : Stacked R x P) :
    (piles n x j).1 = (piles n x i).1 := by
  have a := (z.saved (R.ofAxis i)).size j t.right
  rw [t.left] at a
  exact a

theorem Coiled.scaled (a : Coiled x j s) (t : Twin R i j) (z : Stacked R x P)
    (b : Tight n x) (d : TrueDepth (piles n x i))
    (l : (left s).1 = (evalAt n x.1.1.1.2 i)) (r : (right s).1 = (evalAt n x.1.1.1.2 j)) :
    Scaled s := by
  refine ⟨fun v => ?_,a.zero⟩
  rw [a.len,lengths t z] at v
  have e := (small t z b).gap (chain t) (Nat.pos_of_ne_zero (mt d.head.mpr v.ne'))
  rw [lengths t z] at e
  rw [l,r,a.len,lengths t z,two_mul,e]

end NR15.Chamber
