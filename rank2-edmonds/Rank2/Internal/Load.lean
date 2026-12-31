import Rank2.Internal.Dense

/-! Building the initial bordered surface from the compressed input. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Dense
open Surface Transfer Pencil

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h w t H G N : ℕ} {B S : Mid m K} {a : Left m K}
    {b : Right m K} {u : Fin m → K} {f : Product m} {q : Inverter m}

def load (m : ℕ) : Code (Instance m) (Face m) :=
  .matrix fun i j => match i,j with
    | none,none => .lit false
    | none,some p => .get .fst () p
    | some p,none => .get (.seq .snd .snd) p ()
    | some p,some q => .get (.seq .snd .fst) p q

theorem load_ok (ha : Small g h a) (hB : Small g h B) (hb : Small g h b) (h₂ : 2 ≤ h) :
    Cost g (load m) (a,B,b) (initial a B b) (area m 4) h := by
  rw [← area_eq]
  have he : Low g h (Instance m) (a,B,b) := ⟨ha,hB,hb⟩
  have hl : Cost g (.fst : Code (Instance m) _) (a,B,b) a 0 h := Cost.fst (D := Both (Mat (Line m) (Line m)) (Mat (Line m) Unit)) he.1 (B,b)
  have hr : Cost g (.snd : Code (Instance m) _) (a,B,b) (B,b) 0 h := Cost.snd (A := Mat Unit (Line m)) a he.2
  apply Cost.matrix
  rintro (_|p) (_|q)
  · exact (Cost.lit (A := Instance m) g (a,B,b) false).weaken (by decide) h₂
  · exact hl.cell () q
  · exact (hr.right.cell p ())
  · exact (hr.left.cell p q)

def loaded (f : Product m) (q : Inverter m) :
    Code (Both (Instance m) (Point m)) (Face m) :=
  .seq (.pair (.seq .fst (load m)) .snd) (full f q)

def pointH (N H G h : ℕ) := fullH N H G h
def pointW (m w t : ℕ) := area m 4 + fullW m w t

theorem loaded_ok (hf : MM.Valid f w H) (hq : Elim.Gauss q t (4*N) G)
    (hi : Fintype.card (Ax m) ≤ N) (ha : Small g h a) (hB : Small g h B)
    (hb : Small g h b) (hu : Stage.Bounded g h u) (h₂ : 2 ≤ h) (hr : Resolves B (scales u) S) :
    Cost g (loaded f q) ((a,B,b),u) (point a B S b) (pointW m w t) (pointH N H G h) := by
  have he : Low g h (Instance m) (a,B,b) := ⟨ha,hB,hb⟩
  have hl := Cost.fst (D := Point m) he u
  have hu' : Low g h (Point m) u := hu
  have hv := Cost.snd (A := Instance m) (a,B,b) hu'
  have hd := load_ok ha hB hb h₂
  have hm := full_ok hf hq hi (M := initial a B b) hd.low hu h₂ (shape_regular hr a b)
  have hc := ((hl.seq hd).pair hv).seq hm
  rw [whole hr] at hc
  exact hc.weaken (by unfold pointW; omega) (by simp only [max_self]; apply max_le _ le_rfl; simp only [fullH]; omega)

theorem small_point (hf : MM.Valid f w H) (hq : Elim.Gauss q t (4*N) G)
    (hi : Fintype.card (Ax m) ≤ N) (ha : Small g h a) (hB : Small g h B)
    (hb : Small g h b) (hu : Stage.Bounded g h u) (h₂ : 2 ≤ h) (hr : Resolves B (scales u) S) :
    Small g (pointH N H G h) (point a B S b) :=
  (loaded_ok hf hq hi ha hB hb hu h₂ hr).low

end Rank2.Internal.Dense
