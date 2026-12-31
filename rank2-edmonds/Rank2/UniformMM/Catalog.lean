import Rank2.UniformMM.Compile
import Mathlib.Logic.Equiv.List

/-! Enumerate fixed coefficient tables by a natural code. This is a one-off
search depending only on the desired exponents. -/
set_option autoImplicit false
namespace Rank2.UniformMM.Catalog

abbrev Data := List (List (List ℤ))
abbrev Raw := ℕ × ℕ × ℕ × ℕ × ℕ × Data × Data × Data

def readAt {r i k : ℕ} (a : Data) (l : Fin r) (z : MM.Cell i k) : ℤ :=
  (((a[l.val]?).getD [])[z.1.val]?.getD [])[z.2.val]?.getD 0

def openFile : Raw → Config
  | ⟨d,i,j,k,r,x,y,z⟩ =>
    ⟨d,i,j,k,r,table (readAt x), table (readAt y), table (readAt z)⟩

def entry (v : ℕ) : Config :=
  openFile ((Encodable.decode (α := Raw) v).getD (0,0,0,0,0,[],[],[]))

variable {i j k r : ℕ}

def write (a : Fin r → MM.Cell i k → ℤ) : Data :=
  List.ofFn fun l => List.ofFn fun u => List.ofFn fun v => a l (u,v)

@[simp] theorem read_write (a : Fin r → MM.Cell i k → ℤ) :
    readAt (write a) = a := by
  funext l z
  simp [readAt, write]

def index (d : ℕ) (F : MM.Formula i j k r) : ℕ :=
  Encodable.encode (α := Raw) (d,i,j,k,r,write F.a,write F.b,write F.c)

theorem entry_index (d : ℕ) (F : MM.Formula i j k r) :
    entry (index d F) = config d F := by
  unfold entry index
  rw [Encodable.encodek]
  simp only [Option.getD_some, openFile, read_write]
  rfl

end Rank2.UniformMM.Catalog
