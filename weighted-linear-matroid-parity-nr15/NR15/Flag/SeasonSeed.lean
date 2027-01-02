import NR15.Flag.TorchTwice
import NR15.Root.HiBench
import NR15.Flag.Stamp
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Epoch
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR53.Skew NR53.Skew.Hubs
open NR53.Branched NR53.Branched.Rescan.Period Finset
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom.Pass.Harbor
open NR15.Tier NR15.Tier.Market NR15.Digit NR15.Run NR15.Flag.Numerical
open Vessel Vessel.Win
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {c k : ℕ} {δ : ℝ}
    {d e : Market.Desk F} {K K' : Grid F} {p : Size} {J : Relay.Solver F}
    {a : Change d e}
open NR53.Wedge NR53.Wedge.Recover NR15.Root.Tags Module
variable {v : Point c p d K} {w : Point c p e K'}
    {B : Port v} {D : Port w}
variable {L : Labels} {s : Session B L}
    {ok : NR15.Root.TF.Sound F J} {pos : 0 < δ}
    {Z : Sweep.Output F} (A : Win.Ledger (s.scene ok pos) Z)
open NR15.Flag.Aux.Ridge
open scoped Cassette.RoomZero
set_option synthInstance.maxSize 50000

def blank (F : Type) [Field F] [DecidableEq F] := Cassette.blank F (Dossier F)
theorem fixed_blank {X : Type} : Fixed F (fun _ : X => blank F) :=
  Cassette.zero (X:=Dossier F) (F:=F)

def double (p : Size) (d : Market.Desk F) (K : Grid F) : Torch.Double F :=
  ((Torch.sheet (world d) (mounted d K),keys p d),labels p d)
def paper (p : Size) (d : Market.Desk F) (K : Grid F) (T : TagTree.Array) : Dossier F :=
  ((blank F).1,T,Torch.paired (double p d K),(blank F).2.2.2)

theorem trials (s : Session B L) (ok : NR15.Root.TF.Sound F J) (pos : 0 < δ)
    (T : TagTree.Array) :
    (s.scene ok pos).Trials (paper p d K T) := by
  intro q b i h
  have u := Torch.certified B.r B.walk.walk B.inc
  have key : Function.Injective (fun i : Fin d.n => labels p d i.val) := by
    intro i j e
    dsimp only at e
    rw [labels_at,labels_at] at e
    exact Fin.ext (Zone.physical_injective _ e)
  have key' : Function.Injective (fun i : Fin d.n => keys p d i.val) := by
    intro i j e
    dsimp only at e
    rw [keys_at,keys_at] at e
    exact name_injective v e
  have disj (i j : Fin d.n) : keys p d i.val ≠ labels p d j.val := by
    rw [keys_at,labels_at]
    exact ne_of_lt ((name_low v _).trans_le (Nat.le_add_right ..))
  obtain ⟨r,t⟩ := u.paired_eq (ξ:=keys p d) (ζ:=labels p d) key' key disj h
  have w := u.exact (B.real q b) B.walk v.broad h
  rw [keys_at p d i] at r
  exact ⟨r.trans w,t.trans w⟩

def vacant (F : Type) [Field F] : Aux.Table F := ((0,0),0,0,0)

theorem stored {n m : ℕ} {x : Cabinet F} (e : Win.Scene F n m x) :
    Dock.Inserted e.empty (fun _ => 0) (vacant F) 0 := by
  refine ⟨⟨le_rfl,fun _ y => False.elim (Nat.not_lt_zero _ y),
    fun _ y => False.elim (Nat.not_lt_zero _ y),
    fun _ _ _ y => False.elim (Nat.not_lt_zero _ y),
    fun _ y => False.elim (Nat.not_lt_zero _ y)⟩,?_,fun _ _ _ _ g => False.elim (g rfl)⟩
  rintro b i z (⟨q,_,_,m⟩|⟨j,⟨q,_,h⟩,_⟩)
  · exact False.elim m
  change j ∈ Flock.footprint e.p q 0 at h
  rw [Flock.vacant] at h
  exact False.elim (notMem_empty _ h)

theorem begins {n m : ℕ} {x : Cabinet F} (e : Win.Scene F n m x) :
    e.empty.describes 0 Flock.clear := by
  rw [Contour.describes,Dock.columns]
  exact Flock.initial ..

def board (d : Market.Desk F) := d.x.1.2.2.1.2.1.1
theorem board_eq (d : Market.Desk F) (i j : Fin d.n) :
    Flip.cell (board d) i.val j.val = d.C i j :=
  congrFun (congrFun (NR15.Root.High.Logbook.raw d) i) j

end NR15.Flag.Aux.Epoch
