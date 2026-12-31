import Rank2.Prime.Voltage

/-! Constant-cost operations for the additive tree potential. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}
variable {μ : Fin m → ℕ}
namespace Voltage
open Two
variable {f r : Fin m → K} {c : K}


abbrev Live (d m : ℕ) := Both (Rooted d m) (Point m)
abbrev Test (d m : ℕ) := Code (Live d m) (PrimeReply m)
def level (d m : ℕ) : Code (Live d m) (Point m) := .snd
def col (d m : ℕ) : Code (Live d m) (Track m) := .seq .fst (nonT d m)
def world (d m : ℕ) : Code (Live d m) (TableW m) := .seq .fst (rowT d m)
def ord (d m : ℕ) : Code (Live d m) (Track m) := .seq .fst (.seq .snd .fst)
def ancestor (d m : ℕ) : Code (Live d m) (Track m) := .seq .fst (tree d m)

def radiusF (Y : Code A (TableW m)) (p : Code A (Track m)) (i : SelectV A m) :=
  getGap Y i (.read p i)

def slotF (Y : Code A (TableW m)) (p : Code A (Track m)) (i j : SelectV A m) :=
  Code.divide (getP Y i j) (radiusF Y p j)

def weightF (Y : Code A (TableW m)) (p : Code A (Track m)) (i j : SelectV A m) :=
  Code.add (.sub (.lit true) (slotF Y p i j)) (slotF Y p j i)

variable (Y : Code A (TableW m)) (P : Code A (Track m)) (a b : SelectV A m) (x : A K)
theorem slotF_eq :
    val (slotF Y P a b) x = slot (val Y x) (radii (val Y x) (val P x)) (val a x) (val b x) := by
  rw [slotF,val_divide,getP_eq,radiusF,getGap_eq,val_read]; rfl
theorem weightF_eq :
    val (weightF Y P a b) x = weight (val Y x) (radii (val Y x) (val P x)) (val a x) (val b x) := by
  rw [weightF,val_add,val_sub,val_true,slotF_eq,slotF_eq]; rfl

def writeF (i : Fin m) : Code (Live d m) (Point m) :=
  let u := Code.atIdx (ord d m) i
  let v := Code.read (ancestor d m) u
  Code.write (level d m) u (.add (weightF (world d m) (col d m) u v) (.read (level d m) v))

omit [DecidableEq K] in
theorem none_of_two (ht : (2:K) = 0) (g : Gauge K) : g = none := by
  cases g with
  | none => rfl
  | some a =>
    exfalso
    let _ := a.char
    exact two_ne_zero ht

omit [DecidableEq K] in
theorem low (hr : Ready g h z W) (ht : (2:K) = 0) (f : Fin m → K)
    (p q σ τ : Fin m → Fin m) :
    Low g h (Live d m) ((((z,W),p,q),σ,τ),f) := by
  refine ⟨low_tree hr p q σ τ,?_⟩
  rw [none_of_two ht g]
  exact fun _ => Nat.zero_le _

theorem write_ok (hr : Ready g h z W) (ht : (2:K) = 0) (f : Fin m → K)
    (p q σ τ : Fin m → Fin m) (i : Fin m) :
    Cost g (writeF i) ((((z,W),p,q),σ,τ),f) (next W p τ f (σ i)) 4096 (roof 4096 h) := by
  apply Atomic.cost (low hr ht f p q σ τ)
  · simp only [writeF,slotF,radiusF,level,col,ord,ancestor,world,rowT,row,nonT,non,tree,weightF,getGap,Code.divide,getP,getR,box,Code.get,Code.atIdx,Code.add,Code.sub,cap]; decide
  let a := Code.atIdx (ord d m) i
  let b := Code.read (ancestor d m) a
  let X : Live d m K := ((((z,W),p,q),σ,τ),f)
  change Function.update f (σ i) (val (weightF (world d m) (col d m) a b) X
    + f (τ (σ i))) = _
  rw [weightF_eq]; rfl

def clashF (i j : Fin m) : Code (Live d m) Flag :=
  let u := Code.atIdx (ord d m) i
  let v := Code.atIdx (ord d m) j
  both (.le (.number (j.val+1)) (.number i.val)) (both (edge (world d m) u v)
    (different (.sub (.read (level d m) u) (.read (level d m) v))
      (weightF (world d m) (col d m) u v)))

theorem clash_ok (hr : Ready g h z W) (ht : (2:K) = 0) (f : Fin m → K)
    (p q σ τ : Fin m → Fin m) (i j : Fin m) :
    Tests g (clashF i j) ((((z,W),p,q),σ,τ),f) (clash W p σ f i j) 4096 (roof 4096 h) := by
  apply Atomic.test (low hr ht f p q σ τ)
  · simp only [clashF,both,Atomic.edge,opposite,different,slotF,radiusF,level,col,ord,world,rowT,row,nonT,non,weightF,getGap,Code.divide,getP,getH,getR,box,Code.get,Code.atIdx,Code.add,Code.sub,cap]; decide
  unfold clashF
  rw [val_both,val_le,decide_eq_true_eq,val_number,val_number,val_both,edge_iff,different_iff,
    val_sub,weightF_eq]
  rfl

end Voltage

end Scan

end Rank2.Prime
