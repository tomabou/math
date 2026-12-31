import Rank2.Forest.Prepared
import Rank2.Forest.RoadRoute

/-! Locating and saving a projected discrepancy on a specified row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Memory
open Internal Circuit Code Run PairScan

variable {m p w h : ℕ} {K : Type} [Field K] {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {a : Left m K} {Y : Memory m p} {d : Y.Advice} {j : Line m}

def clue (Y : Memory m p) (d : Y.Advice) (i : Y.nodes) (j : Line m) : Lead m (Fin p) :=
  match d.1 i with
  | none => Lead.selected j (Y.forest.outPivot i)
  | some G => Lead.excluded (Y.forest.set i) j G

theorem Taught.clue_ok (hd : Y.Taught C R v d) (hp : Y.Prepared C R v)
    (i : Y.nodes) (hi : Y.forest.set i j.1 = true)
    (he : (a * Y.forest.Q C (R*v)) () j ≠ 0) :
    (Y.clue d i j).Valid Y.forest.active (Y.forest.tree i) a C (R*v) R := by
  have hg := hd.1 i
  unfold clue
  cases h : d.1 i with
  | none =>
    rw [h] at hg
    exact hp.valid.check_selected (u := ⟨i,(Y.free i).mpr hg⟩) hi he
  | some G =>
    rw [h] at hg
    exact hp.valid.check_excluded hi he
      (Bool.eq_false_iff.mpr (fun e => hg.1 ((Y.free i).mp e))) hg.2

abbrev Note (Y : Memory m p) :=
  Σ i : Y.nodes, Memo (Fin p) Y.forest.active (Y.forest.set i)

def Notes (Y : Memory m p) (j : Line m) (a : Left m K) (C : Mid m K)
    (R : EntryTable m p K) (v : Probe p K) (n : Y.Note) :=
  Y.forest.set n.1 j.1 = true ∧ Saved a C (R*v) R n.2

variable {A : Wire} [DecidableEq K] {g : Gauge K} {x : A K}
    {y : Code A (Forecast.Rows m)} {q : Reader A (Key m (Channel p) Unit)}
    {r : Bank A Unit (Line m)}

def observer (q : Reader A (Key m (Channel p) Unit)) (r : Bank A Unit (Line m)) :
    Sample A m (Option (Fin p)) :=
  ⟨r,fun i j => q (.core i j),fun i c => q (.terminal i (Board.port false c))⟩

theorem observer_ok (hq : Supplies g q x (Board.place C R v u).read w h)
    (hr : Delivers g r x a w h) :
    (observer q r).Ready g x a C (augmented R (R*v)) w h := by
  refine ⟨hr,fun _ _ => hq _,?_⟩
  rintro i (_|c) <;> exact hq _

def notice (Y : Memory m p) (d : Y.Advice) (y : Code A (Forecast.Rows m))
    (q : Reader A (Key m (Channel p) Unit)) (r : Bank A Unit (Line m)) (j : Line m) :
    Select A Y.Note :=
  if hj : Y.forest.active j.1 then
    let i := Y.cover.owner j.1 hj
    (Road.hit d.2 Y.forest.active (Y.forest.tree i) (observer q r)
      (predictor y (Y.forest.set i)) (levels m) (Y.clue d i j)).bind fun e => .label ⟨i,e⟩
  else .fail

theorem noticed (hp : Y.Prepared C R v) (hd : Y.Taught C R v d)
    (hy : Cost g y x (PredictionCode.measured Y.cover.parent C (R*v) (levels m)) 0 h)
    (hq : Supplies g q x (Board.place C R v u).read w h) (hr : Delivers g r x a w h)
    (hw : 4 ≤ w) (hh : 2 ≤ h) (he : (a * Y.forest.Q C (R*v)) () j ≠ 0) :
    Selects g (Y.notice d y q r j) x (Y.Notes j a C R v)
      (captureW (levels m) w) (Sample.peak h) := by
  have hj : Y.forest.active j.1 = true := by
    cases hj : Y.forest.active j.1
    · exact (he (hp.valid.zero_entry hj)).elim
    · rfl
  let i := Y.cover.owner j.1 hj
  have hi := Y.cover.owner_mem j.1 hj
  have hl : Live (Y.forest.set i) (R*v) := fun _ hm =>
    hp.kept.live _ (Y.cover.inside i _ hm)
  rw [notice,dite_eq_left hj]
  have ht := hit_ok (hd.clue_ok hp i hi he) (Y.cover.inside i) hl (hp.kept.edges i)
    (observer_ok hq hr) ((predicted hy hh i).weaken hw le_rfl) (by omega) hh (levels_bound _)
  have hu : Road.Usable d.2 (Y.forest.tree i) := by
    rw [hd.2]
    exact Road.compatible (Y.cover.parent_on i)
  dsimp only
  rw [Road.hit_eq hu le_rfl (hd.clue_ok hp i hi he)]
  exact ht.map fun _ he => ⟨hi,he⟩

end Rank2.Forest.Memory
