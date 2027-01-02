import NR15.Tier.TkVault
import NR15.Tier.SyCircuit
import NR15.Tier.SrRejoin
import NR53.FrameRunApply
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber.Page
open NR53 Front Phys Finset NR15.Petal NR15.Small.Screen Vault Classical
variable {F : Type} [Field F] [DecidableEq F] {n a k i j h q : ℕ}
  {x : Vault.Library F} {z : Cabinet F} {ι : Type*} {T : ι → ℝ}
  {A : ι → Vault.Library F}
set_option maxHeartbeats 1000000


abbrev Bank (F : Type) := Header × Mem Header × Mem (ℕ × Piece F) × Mem ℕ
abbrev Source (F : Type) := SourceTable (Bank F) ℕ

def label (F : Type) : Scope.Cell F Header :=
  .pair (.nat 0) (.pair (.nat 0) (.nat 0))
def stamp (F : Type) [Field F] : Scope.Cell F (Tot F) :=
  .pair (.nat 0) (.pair (.nat 0) (.fld 0))
def mark (F : Type) [Field F] : Scope.Cell F (Spine F) :=
  .pair (label F) (.pair (.pair (.nat 0) (.pair (.nat 0) (stamp F)))
    (.pair (.nat 0) (.pair (.bit false) (.pair (.int 0) (.fld 0)))))
def atom (F : Type) [Field F] : Scope.Cell F (ℕ × Piece F) :=
  .pair (.nat 0) (.pair (.pair (.nat 0) (.nat 0)) (.pair
    (.pair (.nat 0) (.pair (.nat 0) (.pair (.fld 0) (stamp F)))) (mark F)))
def schema (F : Type) [Field F] : Scope.Seal F (Bank F) :=
  .pair (.one (label F)) (.pair (.vec (label F)) (.pair (.vec (atom F)) (.vec (.nat 0))))

def size (x : Library F) := extent x + (2*extent x)*rounds x + rounds x + 2
def head (x : Library F) (i : ℕ) := (stack x i).1
def entry (x : Library F) (k i : ℕ) := key (stack x i) k

def bank (x : Library F) : Bank F :=
  (x.1,tab (0,0,0) (extent x) (head x),
    Flat.image (atom F).val (rounds x) (extent x) (entry x),
    Flat.image 0 (rounds x) (2*extent x) (shelf x))
def pack (x : Library F) : Source F :=
  ((bank x,fun _ => 0),0,size x,logFactor (rounds x))

def locked (x : Library F) := (schema F).copy (size x) (bank x)
def width (b : Bank F) := b.1.1
def check (b : Bank F) (i : ℕ) := b.2.1 i
def list (b : Bank F) (i k : ℕ) := b.2.2.1 (width b*k+i)
def dates (b : Bank F) (k i : ℕ) := b.2.2.2 ((2*width b)*k+i)
def column (b : Bank F) (i : ℕ) : Store F :=
  (((check b i).1,(check b i).2.1,min (check b i).2.2 b.1.2.2),list b i)

theorem locked_size (x : Library F) : (locked x).1 = x.1 := rfl

end NR15.Chamber.Page
