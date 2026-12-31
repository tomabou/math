import NR53.WideLabDual
import NR53.PreimageNames

/-! D.3. Store only the output rows where the accumulated linear map may differ from the identity. Each table entry is read by its original physical indices. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Finset Skew
variable {F : Type} [Field F]

abbrev SparseMap (F : Type) := (Ids × Mem ℤ) × Ids × Grid F

namespace SparseMap
variable (y : SparseMap F)

def group := y.1.1
def N := y.group.1
def addr (i : ℕ) := y.group.2 i
def price := y.1.2
def keys := y.2.1
def body := y.2.2
def key (k : ℕ) := y.keys.2 k
def width := y.keys.1

def entry (i j : ℕ) :=
  if y.price j = y.price i then y.body j i else 0

def correction (z : Mem F) (i k : ℕ) :=
  let j := y.key k
  z j * (y.entry i j - (if j=i then 1 else 0))

def loaded (z : Mem F) (i : ℕ) :=
  z i + ∑ k : Fin y.width, y.correction z i k.val

def loadStep (z : Mem F) (i : ℕ) (v : Mem F) :=
  store v (y.addr i) (y.loaded z (y.addr i))

def moved (z : Mem F) := scan z (y.loadStep z)
def back (z : Mem F) := y.moved z y.N

def step (v : Mem F) (k : ℕ) (w : Mem F) :=
  store w (y.key k) (∑ i : Fin y.N, y.entry (y.addr i.val) (y.key k) * v (y.addr i.val))

def run (v : Mem F) := scan v (y.step v)
def forward (v : Mem F) := y.run v y.width

def charge : ℝ := ((y.N:ℝ)+1)*((y.width:ℝ)+1)

variable {n : ℕ}

structure Represents (y : SparseMap F) (L S : Set (Fin n)) (p : Fin n → ℤ)
    (M : (Fin n → F) ≃ₗ[F] (Fin n → F)) : Prop where
  cells : NR53.Names y.group (fun a : ↥L => a.val.val)
  local_map : ∀ i ∉ L, M (axis F i) = axis F i
  subset : S ⊆ L
  price : ∀ i ∈ L, y.price i.val = p i
  names : NR53.Names y.keys (fun a : ↥S => a.val.val)
  fixed : ∀ j ∉ S, ∀ x, M x j = x j
  read : ∀ j ∈ S, ∀ i ∈ L, y.body j.val i.val = M (axis F i) j

end SparseMap

end NR53.Wedge.Spin.Deferred
