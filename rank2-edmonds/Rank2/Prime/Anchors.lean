import Rank2.Prime.ClosedScan

/-! Quadratic selection of a neighboring row and a nonneighbor in every available column. -/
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

abbrev Refs (m : ℕ) := Both (Track m) (Track m)
abbrev Source (d m : ℕ) := Both (WeightInput d m) (Refs m)
abbrev TestRefs (d m : ℕ) := Code (Source d m) (PrimeReply m)

def Optional (W : Cells m K) (p : Fin m → Fin m) :=
  ∀ ⦃i j⦄, Far W i j → Far W i (p i)

structure HasRefs (W : Cells m K) (p q : Fin m → Fin m) : Prop where
  off : Optional W p
  on : ∀ i, Edge W i (q i)

omit [DecidableEq K] in
theorem HasRefs.all (hs : HasRefs W p q) (hw : Standard W) (hn : Cut.NoCenter W) :
    Anchors W p q :=
  ⟨fun i => hs.off (no_center hw hn i).choose_spec,hs.on⟩

def candidate (side : Bool) (W : Cells m K) (i j : Fin m) :=
  if side then Edge W i j else Far W i j
def candidateF (side : Bool) (i j : Fin m) : Code (WeightInput d m) Flag :=
  if side then edgeF i j else farF i j

def chooseAt (o : Fin m) (b : Bool) (i : Fin m) : Code (WeightInput d m) (AddrV m) :=
  Frag.seek (candidateF b i) (fun j => .addr j) (.addr o)

def chooseAll (o : Fin m) (b : Bool) : Code (WeightInput d m) (Track m) :=
  .tab (chooseAt o b)
def refs (o : Fin m) : Code (WeightInput d m) (Refs m) :=
  .pair (chooseAll o false) (chooseAll o true)

def hitW (m : ℕ) := m*(512+1)+1
def allW (m : ℕ) := m*(hitW m+2)

theorem test_candidate (hr : Ready g h z W) (b : Bool) (i j : Fin m) :
    Tests g (candidateF b i j) (z,W) (candidate b W i j) 512 (roof 512 h) := by
  apply Atomic.test hr.input
  · cases b <;> simp only [candidateF,ite_true,Bool.false_eq_true,ite_false,edgeF,edge,farF,
      far,ne,both,opposite,Bridge.Scene.same,getH,box,Code.get,Code.atIdx,cap] <;> decide
  cases b
  · exact far_iff ..
  exact edge_iff ..

theorem chooseAt_ok (hr : Ready g h z W) (b : Bool) (i o : Fin m) :
    Yields g (chooseAt o b i) (z,W) (fun j => ∀ k, candidate b W i k → candidate b W i j)
      (hitW m) (roof 512 h) := by
  unfold hitW
  rw [show m * (512 + 1) = Fintype.card (Fin m) * (512 + 1) by rw [Fintype.card_fin]]
  apply Yields.seek (w' := 1) (test_candidate hr b i)
  · intro j hj
    exact ⟨j,(Cost.addr ..).weaken le_rfl (Nat.zero_le _),fun _ _ => hj⟩
  intro h
  exact ⟨o,(Cost.addr ..).weaken le_rfl (Nat.zero_le _),fun _ he => (h _ he).elim⟩

theorem chooseAll_ok (hr : Ready g h z W) (b : Bool) (o : Fin m) :
    Yields g (chooseAll o b) (z,W) (fun p => ∀ i j, candidate b W i j → candidate b W i (p i))
      (allW m) (roof 512 h) := by
  choose p hp hs using fun i => chooseAt_ok hr b i o
  have h := Cost.table (I := Fin m) (p := chooseAt o b) hp
  rw [Fintype.card_fin] at h
  exact ⟨p,h,hs⟩

theorem refs_ok (T : Tariff m) (hr : Ready g h z W) (hg : Naji.Prime (Edge W)) (o : Fin m) :
    Executes T g h 1 (refs o) (z,W) (fun r => HasRefs W r.1 r.2) := by
  obtain ⟨p,hp,hh⟩ := chooseAll_ok hr false o
  obtain ⟨q,hq,hu⟩ := chooseAll_ok hr true o
  refine (Billed.first T (hp.pair hq) ?_ ?_).gives
    ⟨fun i _ e => hh i _ e,fun i => hu i _ (hg.has i).choose_spec⟩
  · apply le_trans _ T.work
    unfold allW hitW area allowance
    nlinarith
  rw [max_self]
  exact T.static (by decide)

omit [DecidableEq K] in
theorem refs_low (hr : Ready g h z W) (p q : Fin m → Fin m) :
    Low g h (Source d m) ((z,W),p,q) :=
  ⟨hr.input,fun _ => trivial,fun _ => trivial⟩

def row (d m : ℕ) : Code (Source d m) (TableW m) := .seq .fst .snd
def non (d m : ℕ) : Code (Source d m) (Track m) := .seq .snd .fst
def nbr (d m : ℕ) : Code (Source d m) (Track m) := .seq .snd .snd
def viaInput (p : Task d m) : TestRefs d m := .seq .fst p

theorem useInput {f : Task d m} (hr : Ready g h z W)
    (hf : Executes T g h n f (z,W) (Check W l U)) :
    Executes T g h n (viaInput f) ((z,W),p,q) (Check W l U) :=
  Executes.via (Cost.fst hr.input _) hf

end Scan

end Rank2.Prime
