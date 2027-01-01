import FastLDMI.Execution.Recording.Literals
import FastLDMI.Execution.ReadListing
import FastLDMI.Algorithm

/-! # Loading the parameters before the field and dimensions are supplied -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

/-- The source contains only integer literals. The fixed interpreter and
the literal parameters together specify an algorithm for all dimensions. -/
def source (a : IntegerAlgorithm) : Source :=
  record Empty (FastLDMI.listing a)

def load (p : Source) : Option Global.Concrete.Parameters :=
  (parse Global.Concrete.Listing.Text p).bind Global.Concrete.Listing.readParameters

theorem loaded (a : IntegerAlgorithm) : load (source a) = some a.val := by
  unfold load source
  rw [reads]
  exact Global.Concrete.Listing.read_literal a

theorem single {a b : IntegerAlgorithm} {p : Source}
    (h : load p = some a.val) (k : load p = some b.val) : a = b :=
  Subtype.ext (Option.some.inj (h.symm.trans k))

theorem recovered (a : IntegerAlgorithm) :
    ∃! b : IntegerAlgorithm, load (source a) = some b.val :=
  ⟨a,loaded a,fun _ h => single h (loaded a)⟩

theorem source_injective : Function.Injective source := by
  intro a b h
  exact single (loaded a) ((congrArg load h).trans (loaded b))

end
end FastLDMI.Recording
