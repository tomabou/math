import NR53.BandScaled
import UMP.HIWallBuild
import NR53.BandJoin
import UMP.HIRecordedOpen

/-! Arbitrary orders of the groups are allowed, provided the views
and the numerical tables use that same order. Dummy entries and scaled
representatives are included. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}

def Formed (o : WallOutput s Z t a) (ps : List (UMP.Frozen.Pivot (Node n r N)))
    (v : Feed F) : Prop :=
  ∃ order : LinearOrder (ShellGroup s Z t a),
    letI := imposed order
    let p := readPorts s Z t a
    let m := o.lists (readCutoff s Z t a)
    Bands.Prepared (ceiling m) (staged m) p.start (tipBit s Z t a) a Z
      (table (p.matrix (gradedForm s Z t a ps)) o.vector (ceiling m) (staged m)) v

set_option maxHeartbeats 1000000 in
theorem Formed.spec (h : Completed A s Z) (lo : Lower A s Z (2*a+1))
    (hit : ∃ V U, Augment A s Z V U ∧ distance s V = 2*a+1)
    (good : UMP.Stored.unpack T = fundamental (HI.completed.mp h))
    (bound : 2*n ≤ N) (result : (scheduleLog T N k).1 = .hit (t,ds) a x y)
    (valid : o.Local (ds.map Step2.pivot)) (made : Formed o (ds.map Step2.pivot) v)
    (j₀ : Greedy.Marks u.1 s) (z₀ : Greedy.Marks u.2 Z)
    (pos : 0 < b) (sz : (a+1)*(b*b) ≤ r) :
    Produced A s Z a b u v := by
  let c := scheduleLog_contacts (HI.completed.mp h) good bound result
  have levels := schedule_levels (HI.completed.mp h) good bound (scheduleLog_hit result).1
  obtain ⟨order,input⟩ := made
  let := imposed order
  dsimp only at input
  rw [readPorts_eq c,readCutoff_eq c] at input
  let m := o.lists (cutoff c)
  have built := valid.bases c levels
  let sites := bud_sites_general (HI.completed.mp h) good bound result m
  have cap (i) : (ports c).start i + ceiling m i ≤ 2*a+1 :=
    (Nat.add_le_add_left (ceiling_le m i) _).trans (c.cutoff_cap i)
  obtain ⟨law,grade,bi⟩ := ports_law c
  exact rescaled h lo hit (c.contracts levels) built.genuine built.nodup law cap
    tipBit_le grade bi (built.spans (c.cutoff_stop levels))
    (fun i => Classical.choice (c.paid_side levels built sites i true))
    (fun i => Classical.choice (c.paid_side levels built sites i false))
    (valid.rays c) input j₀ z₀ pos sz

/-! On a known next distance, the recorded run really reaches the
prescribed round. There is no need to guess a successful central pair. -/
section
open Route
variable {z : Ordinary.State F} {d : ℕ}

def logged (z : Ordinary.State F) (d : ℕ) :=
  scheduleLog (UMP.Stored.pack (HI.initial z)) (2*z.1.pairs+z.1.rows) (d/2+1)

theorem hit (h : Tall z d) :
    ∃ t ds x y, (logged z d).1 = .hit (t,ds) (d/2) x y := by
  have b := HI.completed.mp h.valid
  have g := (UMP.Stored.unpack_pack (HI.initial z)).trans (HI.initial_eq h.valid)
  have cap := Nat.le_add_right (2*z.1.pairs) z.1.rows
  have rd := Bands.ready (a := d/2) h.valid (by rw [h.odd];exact h.low)
  unfold logged
  cases eq : (scheduleLog (UMP.Stored.pack (HI.initial z)) (2*z.1.pairs+z.1.rows) (d/2+1)).1 with
  | done v =>
    obtain ⟨t,ds⟩ := v
    have stop := scheduleLog_empty b g cap eq
    obtain ⟨V,Y,k,len⟩ := h.hit
    have ne : 2*(d/2+1)+1 ≤ distance (pairsAt z.1 z.2) V :=
      stop.ready.2 _ (HI.gain h.valid k)
    change distance (pairsAt z.1 z.2) V = d at len
    omega
  | hit v j x y =>
    obtain ⟨t,ds⟩ := v
    have id := (scheduleLog_open b g rd cap eq).1
    subst j
    exact ⟨t,ds,x,y,rfl⟩

theorem receive (h : Tall z d) {v : Feed F}
    {t : HI.Arena F z.1.pairs z.1.rows (2*z.1.pairs+z.1.rows)}
    {x y : Node z.1.pairs z.1.rows (2*z.1.pairs+z.1.rows)}
    {ds : List (Step2 (Node z.1.pairs z.1.rows (2*z.1.pairs+z.1.rows)))}
    {o : WallOutput (pairsAt z.1 z.2) (unitsAt z.1 z.2) t (d/2)}
    (e : (logged z d).1 = .hit (t,ds) (d/2) x y)
    (ok : o.Local (ds.map Step2.pivot)) (made : Formed o (ds.map Step2.pivot) v) :
    Flexible z d v := by
  have g := (UMP.Stored.unpack_pack (HI.initial z)).trans (HI.initial_eq h.valid)
  have low : Lower z.1.matrix (pairsAt z.1 z.2) (unitsAt z.1 z.2) (2*(d/2)+1) :=
    by rw [h.odd];exact h.low
  have cap := Nat.le_add_right (2*z.1.pairs) z.1.rows
  intro b r
  apply provides h
  exact made.spec h.valid low (by rw [h.odd];exact h.hit) g cap e ok
    (fun i => by simp [pairsAt,Input.decode]) (fun i => by simp [unitsAt,singles])
    r.pos r.fit

end

end NR53.Ladder.Wall
