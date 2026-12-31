import Rank2.OnlineCache.Project
import Rank2.Online.PrepareMore
import Rank2.Online.Ordinal

/-! Build a presence mask by one pass over a stream of requested
columns. The two writes are the raw pivot and its projection pivot.
Terminal requests repeat the same address. The fresh scratch vector
is private and is consumed by the next write. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Numbered
variable [Numbered J]

abbrev Bits (J : Type) [Numbered J] := Vector Bool (Numbered.size J)

def Bits.read (u : Bits J) (j : J) : Bool := u[(code j).val]

def Bits.put (u : Bits J) (j : J) : Bits J :=
  u.set (code j).val true (code j).isLt

@[simp] theorem Bits.read_put (u : Bits J) (j k : J) :
    (u.put j).read k = true ↔ k=j ∨ u.read k = true := by
  by_cases h : k=j
  · subst k
    simp [read,put]
  have h' : (code j).val ≠ (code k).val := fun t => h (code.injective (Fin.ext t.symm))
  simp [read,put,h,h']

def trace (f g : I → J) : List I → Bits J → Run (Bits J)
  | [],v => .step v 8
  | i::l,v =>
    let r := trace f g l ((v.put (f i)).put (g i))
    .step r.val (r.work+64)

theorem trace_ok (f g : I → J) (l : List I) (v : Bits J) :
    (trace f g l v).work = 64*l.length+8 ∧
    (trace f g l v).peak=0 ∧
    ∀ j, (trace f g l v).val.read j = true ↔
      v.read j = true ∨ ∃ i ∈ l, (j=f i ∨ j=g i) := by
  induction l generalizing v with
  | nil => simp [trace,Run.step]
  | cons a l ih =>
    specialize ih ((v.put (f a)).put (g a))
    simp only [trace,Run.step,ih.1,ih.2.2,Bits.read_put,List.length_cons,
      List.mem_cons,exists_eq_or_imp,Nat.mul_succ]
    constructor
    · trivial
    exact ⟨trivial,fun _ => by simp only [or_assoc,or_left_comm]⟩

end Rank2.OnlineCache
