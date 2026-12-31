import Rank2.Prime.Anchors

/-! Checking both nonneighbor coefficients, allowing vertices with no nonneighbor in shifted full charts. -/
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

def breaks (W : Cells m K) (p : Fin m → Fin m) (k i : Fin m) :=
  Far W k i ∧ ¬atPair W k i (p k)
def breaksF (k i : Fin m) : Code (Source d m) Flag :=
  both (far (row d m) (.addr k) (.addr i))
    (Atomic.fail (pairF (row d m) (.addr i) (.atIdx (non d m) k) (.addr k)))

omit [DecidableEq K] in
theorem verifies (hn : ∀ k i, ¬breaks W p k i) : Spread W := by
  have ht (k i : Fin m) (hi : Far W k i) : atPair W k i (p k) :=
    not_not.mp (fun h => hn k i ⟨hi,h⟩)
  intro k i j hi hj
  exact ⟨(ht k i hi).1.trans (ht k j hj).1.symm,(ht k i hi).2.trans (ht k j hj).2.symm⟩

theorem breaks_ok (hr : Ready g h z W) (p q : Fin m → Fin m) (k i : Fin m) :
    Tests g (breaksF k i) ((z,W),p,q) (breaks W p k i) 65536 (roof 65536 h) := by
  apply Atomic.test (refs_low hr p q)
  · simp only [breaksF,row,non,Atomic.fail,pairF,Atomic.sumF,Atomic.prodF,far,ne,both,either,
      opposite,Bridge.Scene.same,getP,getR,getH,box,Code.get,Code.atIdx,Code.add,Code.mul,
      Code.sub,cap]; decide
  rw [breaksF,val_both,far_iff,fail_pair]
  rfl

def spread (E : Supply d m) : TestRefs d m :=
  Frag.seek (fun t : Fin m × Fin m => breaksF t.1 t.2)
    (fun t => address (.atIdx (non d m) t.1) (fun j => viaInput (differences E t.1 t.2 j)) E.o)
    (pass E.o)

theorem spread_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W)
    (hp : Optional W p) :
    Executes T g h 29 (spread E) ((z,W),p,q) (Check W 4 (Spread W)) := by
  apply Executes.find (n := 28) (P := fun t => breaks W p t.1 t.2)
    (fun t => breaks_ok hr p q t.1 t.2) (by decide) (count_two m)
  · rintro ⟨k,i⟩ ⟨hn,hb⟩
    apply dispatched (n := 27) (e := .atIdx (non d m) k) (refs_low hr p q) (i := p k) rfl (by simp only [non,Code.atIdx,cap];decide)
    exact useInput hr (differences_ok ha hr hw hn (hp hn) hb)
  intro h
  exact (accept _ (verifies (fun i j => h (i,j)))).mono (by decide)

def spreadOnly (E : Supply d m) : Task d m := .keep (refs E.o) (spread E)

theorem spreadOnly_ok (ha : Available E T true) (hr : Ready g h z W) (hw : Rich W) :
    Executes T g h 30 (spreadOnly E) (z,W) (Check W 4 (Spread W)) := by
  apply (refs_ok T hr hw.prime E.o).keep (l := 29)
  intro y hy _
  exact spread_ok ha (hr.raised T 1) hw hy.off

def spreadDecision (o : Fin m) : TestRefs d m :=
  Frag.seek (fun t : Fin m × Fin m => breaksF t.1 t.2)
    (fun _ => stop o) (pass o)

theorem spreadDecision_ok (hr : Ready g h z W) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (hf : Full W) (hp : Optional W p) :
    Executes T g h 2 (spreadDecision o) ((z,W),p,q) (Check W 6 (Spread W)) := by
  apply Executes.find (n := 1) (P := fun t => breaks W p t.1 t.2)
    (fun t => breaks_ok hr p q t.1 t.2) (by decide) (count_two m)
  · rintro ⟨k,i⟩ ⟨hn,hb⟩
    exact decline _ (fun hm => hb ((hm.silent hw).spread hf hg hn (hp hn)))
  intro h
  exact accept _ (verifies (fun i j => h (i,j)))

end Scan

end Rank2.Prime
