import NR15.Root.Powered

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

abbrev Pack (F : Type) := (Cable × ℕ) × (ℕ × ℕ × Mem (Tag F)) × Index.Plot F
def input (e : Pack F) := e.1.1
def base (e : Pack F) := e.1.2
def low (e : Pack F) := e.2.1.1
def high (e : Pack F) := e.2.1.2.1
def nodes (e : Pack F) := e.2.1.2.2
def size (e : Pack F) := e.2.2.1
def sheet (e : Pack F) := e.2.2.2
def top (e : Pack F) := base e + (high e-low e)
def endAt (e : Pack F) := top e + size e

def spoolOf (e : Pack F) (u : Bool) := spool (input e) u (base e) (low e) (high e) (nodes e)
def names (e : Pack F) := (spoolOf e false).1
def code (e : Pack F) (u : Bool) (keep : Mem Bool) :=
  firing (names e) u (top e) keep (sheet e) (spoolOf e u).2 (size e)
def cell (e : Pack F) (i : ℕ) :=
  lamp (names e) (top e + i) ((sheet e i).1)

def all : Mem Bool := fun _ => true
structure Fabric (X D : Finset ℕ) (x y : Sheet F) (v : ℕ → I → F) (L : Log F)
    (e : Pack F) (line : ℕ → Bool × ℤ) (shade : I → Bool × ℤ) : Prop where
  ready : Looming X D x y v (input e) (base e) line shade
  low : Loom.low e = x.free
  high : Loom.high e = y.free
  known : ∀ i ∈ y.named, nodes e i = y.expression i
  size : Loom.size e = L.length
  listed : Listed (sheet e) L
  legal : Licensed X D y L

variable {B : Pack F} (c₀ : Fabric X D x y v L B line shade)
include c₀

theorem Fabric.ribbon (u : Bool) :
    Ribbon x y D v (input B) (base B) u (names B,(spoolOf B u).2) := by
  have p : names B = (spoolOf B u).1 := plait_common .. 
  rw [p,Prod.mk.eta,spoolOf,c₀.low,c₀.high]
  exact c₀.ready.ribbon c₀.known u

theorem Fabric.laid (u : Bool) (keep : Mem Bool) :
    code B u keep = lay (names B) u (top B) keep 0 L (spoolOf B u).2 := by
  rw [code,c₀.size,fire c₀.listed]

theorem Fabric.paid (u : Bool) (keep : Mem Bool) :
    (code B u keep).1 ≤ (if u then Index.fees y else y.free-x.free) +
      costs u y (chosen keep 0 L) := by
  rw [c₀.laid]
  exact (lay_size (c₀.ribbon u).ink c₀.legal).trans (Nat.add_le_add_right (c₀.ribbon u).size _)

theorem Fabric.guard (u : Bool) (keep : Mem Bool) :
    Guard (base B) (endAt B) (code B u keep) := by
  rw [c₀.laid,endAt,c₀.size]
  have p : Guard (base B) (top B+0) (spoolOf B u).2 := by
    rw [top,c₀.low,c₀.high]; exact (c₀.ribbon u).guard
  exact p.finish (Nat.le_add_right ..)

end NR15.Root.Loom
