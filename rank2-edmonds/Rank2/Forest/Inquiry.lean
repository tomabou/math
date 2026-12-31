import Rank2.Forest.InnerJob

/-!
# Calling the two compressed procedures on the current chart
The decision accepts an independently materialized principal block.
For a positive decision only, the constructive call may read the
whole block through the lazy entry bank.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Component Bundle Code Run Polynomial Forecast

variable {A : Wire} {d m p k w c h n j M N W F G : ℕ} {K : Type} [Field K] [DecidableEq K]
    {a : A K} {g : Gauge K} {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {B : Support m} {T : Tree B} {z : Fin d → K} {Z : Code A (Point d)}
    {r : Reader A (Key m (Channel p) Unit)} {f : Fin p}
    {σ : Fin k ↪ Fin m} {P : ℕ[X]} {E : Code A (Mat (Line k) (Line k))}

def column (r : Reader A (Key m (Channel p) Unit)) (σ : Fin k → Fin m) (f : Channel p) :
    Bank A (Line k) Unit := fun i _ => r (.terminal (atLine σ i) f)

def block (r : Reader A (Key m (Channel p) Unit)) (σ : Fin k → Fin m) :
    Bank A (Line k) (Line k) := fun i j => r (.core (atLine σ i) (atLine σ j))

def fetch (Z : Code A (Point d)) (r : Reader A (Key m (Channel p) Unit))
    (σ : Fin k → Fin m) (f : Channel p) (E : Code A (Mat (Line k) (Line k))) :
    Code A (Feed d k) := .pair Z (.pair E (.matrix (column r σ f)))

def fetchW (k w j : ℕ) := j + matCost (k*2) 1 w

theorem block_ok (hr : Supplies g r a (Board.place C R v u).read w h) (σ : Fin k → Fin m) :
    Delivers g (block r σ) a (subB σ C) w h := fun _ _ => hr _

theorem fetched (hr : Supplies g r a (Board.place C R v u).read w h)
    (hz : Meets (Z.run (height g) a) z 0 0)
    (he : Reads g E a (subB σ C) j h) (f : Channel p) :
    Meets ((fetch Z r σ f E).run (height g) a)
      (z,subB σ C,subR σ (Duo.probe (Board.place C R v u) f)) (fetchW k w j) h ∧
    Small g h (subB σ C) ∧ Small g h (subR σ (Duo.probe (Board.place C R v u) f)) := by
  have hb : Delivers g (column r σ f) a
      (subR σ (Duo.probe (Board.place C R v u) f)) w h := fun i _ => hr _
  have ha := hb.pack
  simp only [Line,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit] at ha
  exact ⟨(pair_meets hz (pair_meets he ha)).weaken (by unfold fetchW; omega) (by omega),
    (block_ok hr σ).small,hb.small⟩

def test (Z : Code A (Point d)) (r : Reader A (Key m (Channel p) Unit))
    (T : Tree B) (e : Covers σ B) (E : Code A (Mat (Line k) (Line k)))
    (q : Decision.Solver d k) : Code A Flag :=
  .seq (fetch Z r σ Board.live E) ((feed d (subTree T e)).seq q)

def examW (k w j n : ℕ) := fetchW k w j + (feedW k+n)
def examH (k d c h : ℕ) (P : ℕ[X]) := h + (high k h + P.eval (c+high k h+d+k))

theorem decision {q : Decision.Solver d k} (e : Covers σ B)
    (hr : Supplies g r a (Board.place C R v u).read w h)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (he : Reads g E a (subB σ C) j h) (hs : Bridge.Safe T C (R*v))
    (hq : Decision.Correct q n P) :
    ∃ y, Meets ((test Z r T e E q).run (height g) a) y (examW k w j n)
      (examH k d c h P) ∧ SafeFail T C (R*v) y := by
  have hi := fetched hr hz he Board.live
  rw [Board.current] at hi
  obtain ⟨y,hy,hv⟩ := queried hq hg hi.2.1 hi.2.2 ((safe T C _ e).mpr hs)
  refine ⟨y,(seq_meets hi.1 hy).weaken le_rfl (by unfold examH; omega),?_⟩
  cases y
  · exact .inl ⟨rfl,fun _ => vanished T C _ e (hv.mp rfl)⟩
  · exact .inr ⟨rfl,fun ha => (by decide : true ≠ false) (hv.mpr (reduce_vanishing e ha))⟩

def search (Z : Code A (Point d)) (r : Reader A (Key m (Channel p) Unit))
    (T : Tree B) (e : Covers σ B) (f : Fin p)
    (kit : Kit k) (q : Internal.Solver d k) :
    Flow A (fun _ : Defect k => Point k) :=
  .after (fetch Z r σ (.inl f) (.matrix (block r σ))) (construct (subTree T e) kit q)

def searchW (k M N W w n : ℕ) :=
  fetchW k w (matCost (k*2) (k*2) w) + constructW k M N W n

def searchH (k d M N F G c h : ℕ) (P : ℕ[X]) := h + constructH k d M N F G c h P

theorem searched {q : Internal.Solver d k} {kit : Kit k} (e : Covers σ B)
    (hr : Supplies g r a (Board.place C R v u).read w h)
    (hz : Meets (Z.run (height g) a) z 0 0) (hg : Stage.Alphabet g c z)
    (hf : Representative T C (R*v) R f)
    (hn : ¬Vanishes (T.predicted C (R*v)) C (R*v) B 0)
    (hk : Works kit M N W F G) (hq : Internal.Correct q n P) :
    Arrives g (search Z r T e f kit q) a (fun t y => Stage.Bounded g (4*c+20) y ∧
      Result (subTree T e) (subB σ C) (subR σ (actual R f)) t y)
      (searchW k M N W w n) (searchH k d M N F G c h P) := by
  have he := (block_ok hr σ).pack
  simp only [Line,Fintype.card_prod,Fintype.card_fin] at he
  have hi := fetched hr hz he (.inl f)
  rw [Board.column] at hi
  have ht := construct_ok hi.2.1 hi.2.2 hg ((safe T C _ e).mpr hf.safe)
    (fun hv => hn (hf.vanishes e hv _)) hk hq
  exact (Arrives.after hi.1 ht).weaken le_rfl (by unfold searchH; omega)

end Rank2.Forest.Inner
