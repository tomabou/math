import Rank2.Forest.Promotion

/-! A dense rank-one scan, charged once at an epoch boundary. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Memory
open Internal Circuit
open scoped Classical

variable {m p h : ℕ} {K : Type} [Field K] [DecidableEq K] {Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v : Probe p K}
    {A : Wire} {g : Gauge K} {x : A K}
    {r : Bank A (Line m) (Fin p)} {a : Pointers Y.forest.active p}

def resetAt (Y : Memory m p) (r : Bank A (Line m) (Fin p))
    (a : Pointers Y.forest.active p) (i : Y.nodes) :
    Select A (Option (Seal (Y.forest.set i) (Fin p))) :=
  let T := Y.forest.tree i
  let f := a.spot T.root (Y.cover.inside i _ T.mem)
  let j : Line m := (T.root,f.1)
  (Challenge.scan (Y.forest.set i) j (fun k _ => r k f.2) id r).bind fun t =>
    match t with
    | none => .label none
    | some t => .label (some (.two j (Challenge.row t) f.2 t.2.2 T.mem t.1.property))

theorem reset_scanned (hy : Y.Prepared C R v)
    (hr : Delivers g r x R 4 h) (ha : a.Valid R) (i : Y.nodes) :
    Selects g (Y.resetAt r a i) x (Y.Check C R v i)
      (count (Y.forest.set i)*(2*p)*23) (4*h+7) := by
  let T := Y.forest.tree i
  let f := a.spot T.root (Y.cover.inside i _ T.mem)
  let j : Line m := (T.root,f.1)
  have hp : (R*unitProbe (K := K) f.2) j () ≠ 0 := by
    rw [mul_unitProbe]
    exact ha _ (Y.cover.inside i _ T.mem)
  have hb : Delivers g (fun k _ => r k f.2) x (R*unitProbe (K := K) f.2) 4 h := by
    rw [mul_unitProbe]
    exact fun k _ => hr k _
  have hh := Challenge.scanned (R := R) (e := id) hb hr
    (RankPanel.full R _ (Y.forest.set i)) j T.mem hp
  rw [Fintype.card_fin] at hh
  unfold resetAt
  refine (hh.bind (v := 0) (b := 0) ?_).weaken le_rfl (by omega)
  rintro (_|t) ht
  · have hn := OnLine.noRankTwo (show OnLine (Y.forest.set i) (R*unitProbe (K := K) f.2)
      (actual R) from ht)
    exact Selects.label ((line_iff (q := T.inputPos (R*v)) T.mem
      (pivot_ne (hy.kept.live _ (Y.cover.inside i _ T.mem)))).mpr hn)
  · rw [Challenge.Obtained,mul_unitProbe] at ht
    refine Selects.label (show _ ∧ _ from ⟨?_,?_⟩)
    · apply Bool.eq_false_iff.mpr
      intro hs
      exact (hy.valid.line ⟨i,hs⟩).noRankTwo
        ⟨f.2,t.2.2,j,Challenge.row t,T.mem,t.1.property,ht⟩
    · change Stamp.Valid (D := Y.forest.active) C R (.inner (.two j (Challenge.row t)
        f.2 t.2.2 T.mem t.1.property))
      change Clear (Stamp.core C R).read [Test.single (minor j (Challenge.row t) f.2 t.2.2)]
      rw [clear_cons,Test.value_single,minor_value]
      exact ⟨ht,Circuit.clear_nil⟩

abbrev Remedy (Y : Memory m p) := {c : Y.Change // Preserves c}

def reset (Y : Memory m p) (r : Bank A (Line m) (Fin p))
    (a : Pointers Y.forest.active p) : Select A Y.Remedy :=
  (Flow.collect (Y.resetAt r a)).bind fun c =>
    if h : Preserves c then .label ⟨c,h⟩ else .fail

theorem reset_ok (hy : Y.Prepared C R v) (hz : Y.Canonical (R*v))
    (hr : Delivers g r x R 4 h) (ha : a.Valid R) :
    Selects g (Y.reset r a) x (fun t => (promote t.val t.property).Original C R v)
      (m*(2*p)*23) (4*h+7) := by
  have hh := Selects.collect
    (U := Y.Check C R v)
    (v := fun i => count (Y.forest.set i)*(2*p)*23) (reset_scanned hy hr ha)
  rw [←Finset.sum_mul,←Finset.sum_mul] at hh
  unfold reset
  refine (hh.bind (v := 0) (b := 0) ?_).weaken
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (total_count_le _ Y.cover.apart)))
    (by omega)
  intro c he
  rw [dite_eq_left (preserves he)]
  exact Selects.label (promoted hy hz he)

end Rank2.Forest.Memory
