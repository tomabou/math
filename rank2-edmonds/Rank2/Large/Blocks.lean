import Rank2.Large.Site

/-! A full small-panel evaluation for one batch at one level.
The ambient chart supplies a sparse column deck. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Code Run Transfer Scheme

variable {m a b n w H D : ℕ} {I J K : Type} [Field K] [Fintype I] [Online.Address I] [Fintype J] [Online.Address J]
  [DecidableEq I] [DecidableEq J] {p : Zones (Fin m)} {g : Gauge K}
  {α : Site m I J} {u : Scheme n w H D} {x : Snapshot α K}
  {B E F : Finset (Line m)} {U : Finset J} {P : Matrix (Line m) (Line m) K}
  {V : Submodule K (Line m → K)}

abbrev Block (B E : Finset (Line m)) (U : Finset J) :=
  Both (Mat B B) (Both (Mat B U) (Mat B E))

abbrev Source (α : Site m I J) := Both α.Frame (Mat (Line m) (Line m))

def action (x : Snapshot α K) (B E : Finset (Line m)) (P : Matrix (Line m) (Line m) K) :=
  axes K B*x.center*pick Pᵀ E

def Snapshot.block (x : Snapshot α K) (B E : Finset (Line m)) (U : Finset J)
    (P : Matrix (Line m) (Line m) K) : Block B E U K :=
  (sectionM x.center B,window B U x.right,action x B E P)

structure Bounded (x : Snapshot α K) (B E : Finset (Line m)) (U : Finset J)
    (P : Matrix (Line m) (Line m) K) (g : Gauge K) (b : ℕ) : Prop where
  center : Small g b (sectionM x.center B)
  right : Small g b (window B U x.right)
  action : Small g b (Site.action x B E P)

def make (u : Scheme n w H D) (α : Site m I J) (p : Zones (Fin m))
    (B E : Finset (Line m)) (U : Finset J) : Code α.Source (Block B E U) :=
  let l : Code α.Source _ := Code.seq Code.fst α.left
  let c : Code α.Source _ := Code.seq Code.fst α.base
  let r : Code α.Source _ := Code.seq Code.fst α.rows
  let d : Code α.Source _ := Code.seq Code.fst α.moved
  let q : Code α.Source _ := Code.seq Code.fst α.pivot
  let deck := (columnView p ((↑) : E → Line m)).via (Code.snd : Code α.Source _)
  .pair (u.localInner α.Y α.Z B α.W l c r d q)
    (.pair (u.rightBlock B α.W α.Z U r)
      (deck.action u α.Y α.Z B α.W l c r d q))

variable [DecidableEq K]

set_option maxHeartbeats 500000 in
theorem make_ok (u : Scheme n w H D) (h : x.Ready g b n) (hp : p.Valid a)
    (hc : Chart P F V) (hv : Divided p V) (hs : Small g b P)
    (hb : Fintype.card B ≤ n) (he : Fintype.card E ≤ n) (hu : Fintype.card U ≤ n)
    (ha : a*2 ≤ n) (hf : Deck.price n (a*2) 4 ≤ w) :
    Bounded x B E U P g (roof n H D b 21) ∧
      Meets ((make u α p B E U).run (height g) (x.frame,P)) (x.block B E U P)
        (50*w) (roof n H D b 21) := by
  have hr : Read u g b (E := α.Source) (x.frame,P) Code.fst x :=
    h.read u ⟨rfl,le_rfl,le_rfl⟩
  have hh : Reads g (Code.snd : Code α.Source _) (x.frame,P) P 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hd := (hc.view hv hp hs ((↑) : E → Line m)).via hh
  have h₁ := inner_ok hr.left hr.base hr.rows hr.moved hr.pivot h.support h.y h.z h.w hb
  have h₂ := rightBlock_ok hr.rows h.quotient hb h.w h.z hu
  have h₃ := hd.action hr.left hr.base hr.rows hr.moved hr.pivot h.support h.y h.z h.w hb he ha hf
  have ht := roof_mono n H D b (show 8 ≤ 21 by decide)
  refine ⟨⟨h₁.expr.2,h₂.expr.2.mono ht,h₃.expr.2⟩,?_⟩
  exact (pair_meets h₁.expr.1 (pair_meets h₂.expr.1 h₃.expr.1)).weaken (by omega) (by omega)

end Rank2.Large.Site
