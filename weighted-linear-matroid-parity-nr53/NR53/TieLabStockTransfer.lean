import NR53.TieLabStockAccess
import NR53.OrioleRateBroad
import NR53.PetrelReadyLoad

/-! Preserve exactly the mask bits used by the outer exchange and reissue controller. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Front Phys Packing Ordinary Restitch Recovery.Extract Substitute.Pool

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {a : I → Launch F} {s : I → Slim.Start F}

abbrev Visible := Mem Bool × Answer

def selectedMasks (v : Recovery.Extract.Readout F) : Visible := (v.1.2.2.2,v.2)
def maskSeal (F : Type) : Scope.Seal F Visible :=
  .pair (.vec (.bit false)) (Window.masks F)

def asReadout (F : Type) [Field F] (d : Visible) : Recovery.Extract.Readout F :=
  (((noneChosen,noneChosen),0,(fun _ => 0),d.1),d.2)

def retained (n : ℕ) (v : Recovery.Extract.Readout F) :=
  asReadout F ((maskSeal F).copy n (selectedMasks v))

theorem fixed_asReadout : Fixed F (asReadout F) := by
  have x := Fixed.var (F:=F) (X:=Visible)
  have a := (Fixed.bit (F:=F) (X:=Visible) false).empty
  have b := Fixed.lit (F:=F) (X:=Visible) 0
  exact ((a.pair a).pair (b.pair (b.empty.pair x.fst))).pair x.snd

theorem retained_labels {j : ℕ} (h : j < n) :
    (retained n v).1.2.2.2 j = v.1.2.2.2 j := ite_eq_left h

theorem retained_pairs {j : ℕ} (h : j < n) :
    (retained n v).2.1 j = v.2.1 j := ite_eq_left h

theorem retained_rows {j : ℕ} (h : j < n) :
    (retained n v).2.2 j = v.2.2 j := ite_eq_left h

/-! Measure the actual run of a single chosen engine, including construction of its directory. -/
def Engine.read (e : Engine F k δ) (w : Launch F) : Recovery.Extract.Readout F :=
  (e.code.run w).1

def Engine.report (e : Engine F k δ) (w : Launch F) : Recovery.Extract.Readout F :=
  retained w.span (e.read w)

/-! Execute the physical engine with a locally reconstructed book and return exactly the three finite masks. -/
def readingCost (t : ℝ) (z : Slim.Start F) := t*(1+Slim.tariff z.1)

/-! The billed physical execution is the engine underlying the two branches of the search bound. -/
def serviceCost (k : ℕ) (δ : ℝ) (N o : ℕ) (w : Launch F) :=
  (Packing.work k o (order w):ℝ)*NR53.Interval.rate δ w.2.2.1 N

end

/-! Finite domains preserved by copying the output masks from a local read. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {n m r k N K o : ℕ} {δ C : ℝ} {e : Engine F k δ}
  {z : Slim.Start F} {w : Launch F} {c : Stock F}
  {v : Recovery.Extract.Readout F} {s : I → Slim.Start F}
open NR53.Branched.UpperFile
variable {v' : Recovery.Extract.Readout F} {j : ℕ}

section

structure Agrees (m n r : ℕ) (v v' : Recovery.Extract.Readout F) : Prop where
  labels : ∀ i < m+n, v'.1.2.2.2 i = v.1.2.2.2 i
  input : ∀ i < m+n, v'.2.1 i = v.2.1 i
  row : ∀ i < r, v'.2.2 i = v.2.2 i

theorem agree_retained (h : m+n+r ≤ j) :
    Agrees m n r v (retained j v) :=
  ⟨fun _ b => retained_labels (by omega),fun _ b => retained_pairs (by omega),
   fun _ b => retained_rows (by omega)⟩

theorem Engine.agrees (e : Engine F k δ) (h : m+n+r ≤ w.span) :
    Agrees m n r (e.read w) (e.report w) := agree_retained h

namespace Agrees
variable (a : Agrees m n r v v')
include a

theorem names (h : j ≤ m+n) :
    chosen j v'.1.2.2.2 = chosen j v.1.2.2.2 :=
  Window.keep_choice h a.labels

theorem pairs (h : j ≤ m+n) :
    chosen j v'.2.1 = chosen j v.2.1 :=
  Window.keep_choice h a.input

theorem originals : chosen m v'.2.1 = chosen m v.2.1 :=
  a.pairs (Nat.le_add_right _ _)

theorem rows : chosen r v'.2.2 = chosen r v.2.2 :=
  Window.keep_choice le_rfl a.row

theorem used : usedLabels (m+n) v'.1 = usedLabels (m+n) v.1 :=
  congrArg Finset.card (a.names le_rfl)

end Agrees

end

/-! The exchange sees the same activated axes even when its input address map is not injective. -/
namespace Agrees
variable (a : Agrees m n r v v')

include a

theorem live {d : Mark.Route} (t : d.1.1 + d.1.2 = m+n) :
    Mark.live d v'.1.2.2.2 = Mark.live d v.1.2.2.2 := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [Mark.live,Mark.live,t,Mark.spread_spec,Mark.spread_spec]
  constructor <;> rintro ⟨k,h,g,l⟩
  · exact ⟨k,h,(a.labels k h).symm.trans g,l⟩
  exact ⟨k,h,(a.labels k h).trans g,l⟩

theorem lost (l : Answer) :
    Branched.lost r l v'.2 = Branched.lost r l v.2 := by
  funext i
  unfold Branched.lost
  by_cases g : i < r
  · rw [tab_in _ _ g,tab_in _ _ g,a.row i g]
  rw [tab_out _ _ (le_of_not_gt g),tab_out _ _ (le_of_not_gt g)]

theorem units (u : Mem ℕ) (l : Answer) :
    Mark.units r u l v'.2 = Mark.units r u l v.2 := by
  rw [Mark.units,Mark.units,a.lost]

theorem attached (l : Answer) (d : Addr) (x : Wave F) (t : x.width = n) :
    x.attach m r d l v' = x.attach m r d l v := by
  unfold Wave.attach
  rw [a.live (d:=Mark.route m x.width d x.owner) (by change m+x.width = m+n;rw [t]),a.units]

end Agrees

end

end NR53.Branched.Rescan.Period.Stock
