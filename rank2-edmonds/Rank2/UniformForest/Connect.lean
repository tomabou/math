import Rank2.UniformForest.Outline
import Rank2.Forest.Admission

/-! Readers for an actual interval entrance, pulled banks, and the
live column changed by a renewal. Each operation returns executable
source-indexed kernels. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open Forest Online Circuit
variable {m p c b : ℕ} {A : Wire}
    {Y : Memory m p} {J : Journal Y} {L : Expansion m p} {S : Y.Stamps}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
namespace Reader
variable {d n : ℕ} {I J U : Type} {B : Wire} {b' q' : ℕ}

@[macro_inline] def pull {p : Code B A} {f : Circuit.Reader A I}
    (r : Reader f c b) (e : EC p c b') :
    Reader (fun i => Code.seq p (f i)) (c+b'+1) (b'+b+1) where
  slot i := (e.seq (r.slot i)).mono (by omega) le_rfl
  room := by have := r.room;omega

@[macro_inline] def lift {f : Circuit.Reader A I} (r : Reader f c b)
    {v w : ℕ} (hc : c ≤ v) (hb : b ≤ w) (he : w+1 ≤ v) :
    Reader f v w where
  slot i := (r.slot i).mono hc hb
  room := he

@[macro_inline] def rebuilt {f : Bank A (Line m) (Line m)} {g : Bank A (Line m) (Fin p)}
    {a t : Bank A (Line m) Unit}
    (e : ∀ i j, EC (f i j) c b) (h : ∀ i j, EC (g i j) c b)
    (l : ∀ i, EC (a i ()) c b) (r : ∀ i, EC (t i ()) c b)
    (hc : b+1 ≤ c) :
    Reader (Rebuild.reader f g a t) c b where
  slot k := by
    rcases k with ⟨i,j⟩|⟨i,j | (_|_)⟩|u
    · exact e i j
    · exact h i j
    · exact l i
    · exact r i
    · exact (EC.lit false (c:=c) (by omega)).mono le_rfl (Nat.zero_le b)
  room := hc

def entrance (d m n p : ℕ) :
    Reader (Epoch.Start.reader d m n p) 4096 64 := by
  unfold Epoch.Start.reader
  refine rebuilt ?_ ?_ ?_ ?_ (by decide)
  all_goals intros;emit_ec

@[macro_inline] def switched {t : Rebuild.Task A d m p}
    (r : Reader t.depot.base c b) :
    Reader ((t.pull (Code.fst (B:=Expansion.Columns m p))).switch Code.snd)
      (c+32) (b+16) where
  room := by have := r.room;omega
  slot k := by
    rcases k with ⟨i,j⟩|⟨i,j | (_|_)⟩|u
    · exact (EC.fst.seq (r.slot (.core i j))).mono (by omega) (by omega)
    · exact (EC.fst.seq (r.slot (.terminal i (.inl j)))).mono (by omega) (by omega)
    · have he : EC (Code.get (Code.seq (Code.snd (A:=A) (B:=Expansion.Columns m p))
          Code.snd) i ()) 32 16 := by emit_ec
      exact he.mono (by omega) (by omega)
    · exact (EC.fst.seq (r.slot (.terminal i (.inr true)))).mono (by omega) (by omega)
    · exact (EC.fst.seq (r.slot (.frozen u))).mono (by omega) (by omega)

end Reader
end Rank2.UniformForest
