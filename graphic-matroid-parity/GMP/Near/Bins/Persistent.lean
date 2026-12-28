import GMP.Near.Bins.Network

/-!
# Data surviving a change of numerical state

A stored inner table and the invalidation mask survive. The
thresholds only refine the previous list of comparisons. The
outer table is rebuilt, so its numerical decision may change
without a monotonicity assumption.
-/

namespace GMP.Near.Bins

abbrev Memory (E : Type) := ((Depot × Mask) × E) × Prefix.Table

variable {E : Type}

def home (m : Memory E) := m.1.1.1
def memoryBank (S : Snapshot E) (A : ℕ) (m : Memory E) :=
  S.bank m.1.2 + A*Prefix.total m.2

structure Primed (s : File) (S : Snapshot E) (c : Cuts) (m : Memory E) : Prop where
  file : Bins.file (home m) = s
  stock : Stock (home m)
  valid : S.valid m.1.2
  mask : Partial (home m,c) m.1.1.2
  table : ∃ d, Inner (home m) d ∧ Prefix.Stored (pool (home m,c) S) d m.2

structure Changes (S T : Snapshot E) : Prop where
  refs : S.references ≤ T.references
  delete : ∀ i, T.active i → S.active i
  merge : ∀ i j, S.color i = S.color j → T.color i = T.color j
  keep : ∀ i j, j ≤ S.references → S.color i = S.key j → T.color i = T.key j

variable {S T : Snapshot E} {z : Depot} {c c' : Cuts} {x : Epoch}

theorem Changes.refl (S : Snapshot E) : Changes S S :=
  ⟨le_rfl,fun _ h => h,fun _ _ h => h,fun _ _ _ h => h⟩

theorem Changes.inner (h : Changes S T) (refine : Refines c c') :
    Prefix.Advances (pool (z,c) S) (pool (z,c') T) := by
  refine ⟨le_rfl,?_,h.merge⟩
  rintro j _ i ⟨eq,free,live⟩
  exact ⟨eq,fun lt m => free lt (m.later refine),h.delete _ live⟩

theorem Changes.current (h : Changes S T) (N : Network) (R : Rule x) (d r f A B) :
    Union.Advances (scene N R S d r f A B) (scene N R T d r f A B) :=
  ⟨rfl,rfl,h.refs,fun _ _ _ a => ⟨a.1,h.delete _ a.2⟩,h.keep⟩

theorem Primed.later {m : Memory E} {s : File} (h : Primed s S c m)
    (later : Changes S T) (refine : Refines c c') (e : E) (valid : T.valid e) :
    Primed s T c' ((m.1.1,e),m.2) := by
  obtain ⟨d,dir,table⟩ := h.table
  refine ⟨h.file,h.stock,valid,⟨h.mask.1,?_⟩,d,dir,table.later (later.inner refine)⟩
  exact fun i hi yes => (h.mask.2 i hi yes).later refine

end GMP.Near.Bins
