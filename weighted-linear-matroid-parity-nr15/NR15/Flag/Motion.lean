import NR15.Digit.Frame
import NR15.Flag.Depth
import NR53.SplitMove

/-! Motion at an arbitrary prescribed width. The existing clock is
entered with the leftover time of each live singleton added to its
price. The accompanying physical tableau, cumulative directory, and
dual quotes use exactly the same walk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Motion
open NR53 NR53.Branched Phase Phys Packing
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ}
  {A : Mat F r p} {c : Fin p → ℤ}

abbrev Plan := ℕ × Mem ℕ × Digit.Tail
abbrev Task (F : Type) := (ℕ × Plan) × Digit.Frame F
variable (x : Task F)

def size := x.1.1
def horizon := x.1.2.1
def extra := x.1.2.2.1
def tail := x.1.2.2.2
def frame := x.2
def mask := (frame x).1.1
def cover := (frame x).1.2.2.1
def index := (frame x).1.2.2.2
def old := (cover x).1
def prep := increase (old x) (size x) (mask x).2 (extra x)
def clock := start (prep x) (horizon x)
def endAt := moved (prep x) (horizon x)
def tip := terminal (prep x) (horizon x)
def book := track (prep x) (horizon x) (index x)
def quota := Quotes.revalue (Digit.width (frame x)) (cover x).2.1.2
  (old x).1.1.2 (clock x)
def fresh := Quotes.tune (Digit.width (frame x),(quota x).2,
  (quota x).1.1.1.1.2,(endAt x).1.1.2)

def surface : Surface F := (endAt x,((cover x).2.1.1,fresh x),(cover x).2.2)
def result : Digit.Frame F :=
  ((mask x,tail x,surface x,book x),(frame x).2)

def origin (r p e : ℕ) := Digit.view r p e (frame x)
def target (r p e : ℕ) := Digit.view r p e (result x)
def costs (c : Fin p → ℤ) := markedCost c (Substitute.Pool.chosen p (frame x).2.1)

structure Fits (A : Mat F r p) (c : Fin p → ℤ) (e : ℕ) (x : Task F) : Prop where
  rows : size x = r
  stored : Digit.Stored A c (origin x r p e) (frame x)
  charge : ∀ i ∈ (origin x r p e).live,
    (origin x r p e).dual.price i - (extra x i.val:ℤ) =
      (target x r p e).dual.price i - horizon x
  valid : Feasible A (costs x c) (target x r p e).dual
    (origin x r p e).chosen (origin x r p e).live

variable {x : Task F}
local notation "U" => origin x r p e
local notation "V" => target x r p e

theorem selected (x : Task F) (i : Fin r) : (mask x).2 i.val = true ↔ i ∈ (origin x r p e).live :=
  Substitute.Pool.chosen_iff.symm

theorem Fits.prepared (v : Fits A c e x) :
    Branched.Ready A (costs x c) (U).chosen (U).live (Ordinary.shift (V).dual (horizon x)) (prep x) := by
  rw [prep,v.rows]
  exact v.stored.full.ready.adjust (selected (p:=p) (e:=e) x) (fun i => v.charge i i.property)

namespace Fits
variable (v : Fits A c e x)
include v

theorem unchanged : (endAt x).1.1.1.1 = (old x).1.1.1.1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,g⟩ := v.prepared
  exact (Front.walk (g.stacked (horizon x))).finished.2.2

theorem anchored_out : anchored (endAt x) := by
  obtain ⟨n,_,_,_,_,_,_,_,_,_,_,g⟩ := v.prepared
  have j := Front.walk (g.stacked (horizon x))
  have u : Bands.Ordered (prep x).1.1.1.1.1 (start (prep x) (horizon x)) :=
    v.stored.ordered
  rw [g.length] at u
  rw [Branched.anchored,v.unchanged]
  change Bands.Ordered (prep x).1.1.1.1.1 _
  rw [g.length]
  have t := u.walk j
  exact t

theorem prices : Quotes.Exact (Digit.width (frame x)) (start (endAt x) 0) (fresh x) := by
  obtain ⟨n,_,_,_,_,_,_,_,_,_,_,g⟩ := v.prepared
  have l : Digit.width (frame x) = n := g.length
  have u : Quotes.Exact n (start (old x) 0) (cover x).2.1.2 := by
    rw [← l];exact v.stored.full.split
  have d := u.revalued (z':=clock x) rfl rfl (g.stacked (horizon x))
  rw [fresh,quota,l,Quotes.revalue_first]
  exact d.tuned rfl rfl

theorem tight : Result A (costs x c) (U).chosen (U).live (V).dual (tip x) (old x).1.2 :=
  v.prepared.result v.valid

theorem genuine :
    Genuine A (costs x c) (V).dual (U).chosen (U).live (mask x)
      (endAt x,reset r (cover x).2.2 (mask x) (tail x).1 (cover x).2.1,(cover x).2.2)
      (book x) := by
  obtain ⟨n,τ,C,s,q,z,d,g⟩ := v.stored.full.shared
  have u : Light (U).live (prep x) := v.stored.full.sparse
  have y : Filed τ C s (prep x) := by
    rw [prep,v.rows]
    exact q.filed.adjust (selected (p:=p) (e:=e) x)
  have k : Indexed τ (prep x) (index x) := by
    rw [prep,v.rows]
    exact d.adjust q.filed (selected (p:=p) (e:=e) x)
  refine ⟨u.moved v.prepared,v.prepared.moved v.valid,n,τ,C,s,
    ⟨q.base,q.signed,y.full_run v.prepared v.valid⟩,?_,k.cross y v.prepared v.valid,
    ⟨g.fields,g.axes,g.pair⟩⟩
  change Holds _ _ _ _ _ _ (endAt x).1.1.1.1.2 _ _ _
  rw [v.unchanged]
  exact z.reset (N:=(V).dual) (fun _ => rfl)

theorem full :
    Full A (costs x c) (V).dual (U).chosen (U).live (mask x) (surface x) (book x) := by
  apply v.genuine.exact
  rw [v.unchanged]
  exact v.prices


theorem tracks : Chart.Tracks A (U).chosen (U).live (surface x) (frame x).2.2 := by
  obtain ⟨d,w,u⟩ := v.stored.tracks
  refine ⟨d,w,?_⟩
  intro n hn a t
  apply u n _ a t
  change n = (old x).1.1.1.1.1
  exact hn.trans (congrArg Prod.fst v.unchanged)

theorem stored_out : Digit.Stored A c (V) (result x) := by
  refine ⟨rfl,v.full,v.anchored_out,v.stored.sides,v.tracks,?_,?_⟩
  · change (endAt x).1.1.1.1.2 ≤ 2*r
    rw [v.unchanged]
    exact v.stored.rows
  · change (endAt x).1.1.1.1.1 ≤ 2*(p+r)
    rw [v.unchanged]
    exact v.stored.span

end Fits
end NR15.Flag.Motion
