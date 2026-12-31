import Rank2.OnlineRename.Index

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineRename
open Online Online.Ordinal
open Forest Forest.Epoch UniformForest OnlineFrame OnlineStrips
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {p t v u : ℕ} {s : Lane m p} {Y : Memory m p}
    {e : I → Line m} {r : Registers A s d n} {W : Support m}
    {key : Address I}

open UniformDense (Post)

def cost (n : ℕ) := 32768*(n+1)*limit (n+1)


def pack (I : Type) [DecidableEq I] [Address I] [Listing I] [Numbered I] [Ranked I]
    (hf : Listing.fee I ≤ 32) : Run (Indexed I inferInstance) :=
  let l := Listing.make (I:=I) ()
  let fin : Fintype I := ⟨⟨l.val,by
    exact Multiset.coe_nodup.mpr (Online.Sorted.nodup Listing.sorted)⟩,
    fun i => by
      change i ∈ (l.val : Multiset I)
      exact Multiset.mem_coe.mpr (Listing.all i)⟩
  .step ⟨⟨fin,inferInstance,inferInstance,rfl,inferInstance,hf⟩,inferInstance,inferInstance⟩
    (l.work+128)

theorem pack_ok [DecidableEq I] [Address I] [Listing I] [Numbered I] [Ranked I] [Fintype I] (hf : Listing.fee I ≤ 32) :
    Post (pack I hf) (cost (Fintype.card I)) 0 (fun _ => True) := by
  have hs := Listing.work (I:=I)
  rw [Listing.length] at hs
  refine ⟨trivial,?_,le_rfl⟩
  dsimp only [pack,Run.step]
  have hv := Nat.mul_le_mul hf (Nat.mul_le_mul_right (Fintype.card I + 1)
    (Nat.mul_le_mul_left 512 (limit_mono (show Fintype.card I ≤ Fintype.card I+1 by omega))))
  refine Nat.add_le_add_right (hs.trans hv) 128 |>.trans ?_
  unfold cost limit
  ring_nf
  omega

/-- Creating a new finite index supplies the actual enumeration in the
dictionary, and charges for generating the list. -/
def init (n : ℕ) : Run (Indexed (Fin n) inferInstance) :=
  pack _ (by exact (by decide : 1 ≤ 32))

theorem init_ok (n : ℕ) : Post (init n) (cost n) 0 (fun _ => True) := by
  simpa only [init,Fintype.card_fin] using pack_ok (I:=Fin n) (by exact (by decide : 1 ≤ 32))

@[macro_inline] def compress [Fintype I] (u : Indexed I key) :
    Run (Indexed (Fin (Fintype.card I)) inferInstance) :=
  Eq.mp (congrArg (fun n => Run (Indexed (Fin n) inferInstance)) (size u))
    (init u.numbering.size)

@[macro_inline] def compact [Fintype I] (u : Indexed I key) :
    Indexed (Fin (Fintype.card I)) inferInstance := (compress u).val

theorem compress_eq [Fintype I] (u : Indexed I key) :
    compress u = init (Fintype.card I) :=
  by
    suffices ∀ i j (h : i = j), Eq.mp (congrArg (fun n => Run (Indexed (Fin n) inferInstance)) h) (init i) = init j from this _ _ (size u)
    rintro i _ rfl
    rfl

theorem compress_ok [Fintype I] (u : Indexed I key) :
    Post (compress u) (cost (Fintype.card I)) 0 (fun _ => True) := by
  rw [compress_eq]
  exact init_ok _

end Rank2.OnlineRename

