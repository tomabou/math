import Rank2.Device.Serialize.Config
import Rank2.Device.Serialize.Inventory

/-! Read a certified constant table directly from a flat list of
natural words. `Accept` is a proposition about the fixed table. It is
erased and provides no executable witness. The decoder reconstructs
the actual terms and samples by parsing the supplied list. -/
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Rank2.Device.Serialize
open OnlineExposure.Program

def putCatalog (x : Catalog) : List ℕ := putRaw (rows x)

def Accept (v : List ℕ) : Prop := ∃ x : Catalog, putCatalog x = v

theorem accept_putCatalog (x : Catalog) : Accept (putCatalog x) := ⟨x,rfl⟩

variable {v : List ℕ}

theorem Accept.parsed (h : Accept v) : (getRaw v).isSome := by
  obtain ⟨x,rfl⟩ := h
  simp [putCatalog]

def unpack (v : List ℕ) (h : Accept v) : Raw := (getRaw v).get h.parsed

@[simp] theorem unpack_put (x : Catalog) (h : Accept (putCatalog x)) :
    unpack (putCatalog x) h = rows x := by
  simp [unpack,putCatalog]

theorem Accept.origin (h : Accept v) : Origin (unpack v h) := by
  have h' := h
  obtain ⟨x,rfl⟩ := h'
  exact ⟨x,(unpack_put x h).symm⟩

def getCatalog (v : List ℕ) (h : Accept v) : Catalog := restore (unpack v h) h.origin

@[simp] theorem get_putCatalog (x : Catalog) (h : Accept (putCatalog x)) :
    getCatalog (putCatalog x) h = x := by
  simp [getCatalog]

theorem put_getCatalog (v : List ℕ) (h : Accept v) :
    putCatalog (getCatalog v h) = v := by
  have h' := h
  obtain ⟨x,rfl⟩ := h'
  rw [get_putCatalog]

theorem putCatalog_injective : Function.Injective putCatalog := by
  intro x y e
  have h := accept_putCatalog x
  have t : ∀ v, putCatalog y = v → ∀ hv, getCatalog v hv = y := by
    intro v he hv
    subst v
    exact get_putCatalog _ _
  exact (get_putCatalog x h).symm.trans (t _ e.symm h)

end Rank2.Device.Serialize
