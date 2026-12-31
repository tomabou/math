import NR53.WideLabSupported
import NR53.LaneStock

/-! The same frozen index serves both the full-horizon trial and the commit. Changing the starting prices and the trial array preserves every physical pile. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Window.Wide
open Finset Front Phys Front.Look Phys.Uncut Forest Phase Locations Graph
open Events (answer horizon)
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : I → Job F} {V : I → RankedGrid F}
  {K₁ N₁ s₁ B : I → ℕ} {x : Job F} {δ : ℝ} {e K U : ℕ}
  {D : I → Archive.Wide.Seed F} {J : Issuer F}
variable (engine : Timeline.Track.Wide.Service J δ (Timeline.Track.Wide.price δ e) logFactor)
  (u₁ : ∀ i, Equipped (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
  (a₁ : ∀ i, Events.Eligible (X i))
  (w₁ : ∀ i, Stock (X i) (B i) ∧ (X i).1.1.1 + 1 ≤ K₁ i)
  (l₁ : ∀ i, N₁ i ≤ B i)

section

structure WithSeed (x : Job F) (d : Archive.Wide.Seed F) (K U : ℕ) : Prop where
  init : Archive.Wide.Primitive d (axes x.2) (fun i => thinPile (x.2.2 i))
  limit : Archive.Wide.capacity d ≤ 10000*U*K

variable {s : Archive.Wide.Seed F}

theorem WithSeed.trial (q : WithSeed x s K U) (w : Stock x U)
    (l : x.1.1.1 + 1 ≤ K) (M : ℕ) :
    Timeline.Track.Wide.Supported (axes x.2) (Events.trial x M) s K U :=
  ⟨(w.trial M).trimmed,(w.trial M).count,fun i => (w.ink i).trans (by omega),
    q.init,q.limit⟩

theorem WithSeed.commit (q : WithSeed x s K U) (w : Stock x U)
    (l : x.1.1.1 + 1 ≤ K) :
    Timeline.Track.Wide.Supported (axes x.2) (Events.commit x) s K U :=
  ⟨w.commit.trimmed,w.commit.count,fun i => (w.ink i).trans (by omega),q.init,q.limit⟩

def drivePrice (δ : ℝ) (e : ℕ) (x : Job F) (K U : ℕ) :=
  work x + Timeline.Track.Wide.price δ e K U

theorem work_le_price (δ : ℝ) (e : ℕ) (x : Job F) (K U : ℕ) :
    work x ≤ drivePrice δ e x K U :=
  le_add_of_nonneg_right (Timeline.Track.Wide.price_nonneg ..)

theorem price_le_drive (δ : ℝ) (e : ℕ) (x : Job F) (K U : ℕ) :
    Timeline.Track.Wide.price δ e K U ≤ drivePrice δ e x K U :=
  le_add_of_nonneg_left ((readyWork id).budget.nonneg x)

def feed (x : Job F) (v : RankedGrid F) (K N s : ℕ) (d : Archive.Wide.Seed F) :=
  (session x v K N s,d)

end

/-! A full-horizon trial reads the initial records once and accounts for the trial rows and the whole numerical call. -/
section
variable (r₁ : ∀ i, WithSeed (X i) (D i) (K₁ i) (B i))

section

include engine u₁ w₁ l₁ r₁

theorem drive_reports (d : 0 < δ) :
    Paced F (fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i))
      (fun i => reports (X i) (horizon (X i)))
      (fun i => drivePrice δ e (X i) (K₁ i) (B i)) (fun i => logFactor (B i)) := by
  have q := engine.trial (K₁:=K₁) (N₁:=N₁) (s₁:=s₁) d
    (fun i => (u₁ i).trial ((u₁ i).trials (horizon (X i)))) (fun i => (u₁ i).fit)
    (fun i => (r₁ i).trial (w₁ i).1 (w₁ i).2 (horizon (X i))) l₁
    (fun i => (u₁ i).room) (fun i => 4*horizon (X i))
  have p := (pay_far X V K₁ N₁ s₁).mono (fun i => work_le_price δ e _ (K₁ i) (B i))
  exact (((Paid.input.fst.seq p).pair Paid.input.snd).paced _).seq
    (q.mono (fun i => price_le_drive _ _ _ _ _))

theorem drive_measure (d : 0 < δ) :
    Paced F (fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i))
      (fun i => measure (X i) (horizon (X i)))
      (fun i => drivePrice δ e (X i) (K₁ i) (B i)) (fun i => logFactor (B i)) := by
  let m := fun i => horizon (X i)
  have h := fun i => work_le_price δ e (X i) (K₁ i) (B i)
  have q := readyWork X
  have y := (Paid.input (F:=F) (a:=fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i))
    (T:=fun i => drivePrice δ e (X i) (K₁ i) (B i))).fst
  have u := y.fst.seq ((Events.paid_horizon (fun i => parts (X i))).mono h)
  have c := (((y.fst.pair u).seq ((paid_capPlan (fun i => parts (X i)) m).mono h)).paced _).pair
    (drive_reports engine u₁ w₁ l₁ r₁ d)
  have l := paid_table (F:=F) (x:=fun i => (X i).1) (y:=fun i => planTo (X i).1 (m i))
    (s:=fun i => reports (X i) (m i)) q (fun i => by unfold spanTree;omega)
    (fun i => plan_small _ _)
  exact ((y.fst.fst.paced _).pair c).thenPaid (l.mono h)

end

/-! Clip the trial answers and prepare a committed call. The seed is already part of the input and does not enter this scalar calculation. -/
section

include engine u₁ w₁ l₁ r₁

include a₁

theorem drive_answer (d : 0 < δ) :
    Paced F (fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i))
      (fun i => Events.answer (X i))
      (fun i => drivePrice δ e (X i) (K₁ i) (B i)) (fun i => logFactor (B i)) := by
  let m := fun i => horizon (X i)
  let y := fun i => planTo (X i).1 (m i)
  let l := fun i => measure (X i) (m i)
  let g := fun i => extent (X i)
  let n := fun i => (y i).2.1.1
  let z := fun i => (y i,l i)
  let T := fun i => drivePrice δ e (X i) (K₁ i) (B i)
  have q := readyWork X
  have c := fun i => work_le_price δ e (X i) (K₁ i) (B i)
  have h := q.budget.grow c
  have b (i) : (n i:ℝ) ≤ T i := (q.line i (plan_small (X i) (m i)).le).trans (c i)
  have w := (Paid.input (F:=F)
    (a:=fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i)) (T:=T)).fst
  have p := w.fst.pair (w.fst.seq ((Events.paid_horizon (fun i => parts (X i))).mono c))
  have s := (p.seq ((paid_capPlan (fun i => parts (X i)) m).mono c)).paced _ |>.pair (drive_measure engine u₁ w₁ l₁ r₁ d)
  have e : Paid F z g T :=
    (Events.paid_extreme (y:=y) (l:=l) h b).congr (fun i => (a₁ i).same)
  have f : Paid F z (fun i => (n i,g i,l i)) T :=
    Paid.input.fst.snd.fst.fst.pair (e.pair Paid.input.snd)
  have j := Events.paid_clip (F:=F) (n:=n) (d:=g) (l:=l) h b
  exact s.thenPaid (e.pair (f.seq (j.congr (fun i => (a₁ i).clipped))))

theorem drive_issue (d : 0 < δ) :
    Paced F (fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i))
      (fun i => issue (X i) (V i) (K₁ i) (N₁ i) (s₁ i))
      (fun i => drivePrice δ e (X i) (K₁ i) (B i)) (fun i => logFactor (B i)) := by
  let T := fun i => drivePrice δ e (X i) (K₁ i) (B i)
  have h (i) : work (X i) ≤ T i := work_le_price _ _ _ _ _
  have k := (readyWork X).budget.grow h
  have y := (Paid.input (F:=F)
    (a:=fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i)) (T:=T)).fst
  have q := ((y.fst.paced _).pair (drive_answer engine u₁ a₁ w₁ l₁ r₁ d)).thenPaid ((paid_instruction X).mono h)
  have g := q.snd.thenFixed fixed_control k
  have p := q.fst.pair q.snd.fst.fst.snd
  have n := y.fst.snd.fst.fst.fst.fst.fst
  exact p.pair (((y.snd.fst.pair (n.pair y.snd.snd.fst)).paced _).pair
    (g.pair (y.snd.snd.snd.paced _)))

end

/-! The committed grid and cabinet agree with the selected pair of mathematical outputs. Each restored stack uses its exact archived history. -/
section

include engine u₁ w₁ l₁ r₁

include a₁ in
theorem drive_send (d : 0 < δ) :
    ∃ W : I → Grid F, (∀ i, Stored (send (X i)).2.1 (W i)) ∧
      Paced F (fun i => feed (X i) (V i) (K₁ i) (N₁ i) (s₁ i) (D i))
        (fun i => result (X i) (W i))
        (fun i => drivePrice δ e (X i) (K₁ i) (B i))
        (fun i => logFactor (B i)) := by
  have e := drive_issue engine u₁ a₁ w₁ l₁ r₁ d
  obtain ⟨Y,h,j⟩ := engine.commit (K₁:=K₁) (N₁:=N₁) (s₁:=s₁) d
    (fun i => (u₁ i).commit (u₁ i).width (u₁ i).selected) (fun i => (u₁ i).fit)
    (fun i => (r₁ i).commit (w₁ i).1 (w₁ i).2) l₁
  have q (i) : (Y i).1 = thin (conclude (Events.commit (X i))) ∧
      (∀ a, Stored (close (conclude (Events.commit (X i))) a) (Y i).2) ∧
        litData (expose (Y i)) = litData (conclude (Events.commit (X i))).1.1 := by
    obtain ⟨_,_,z⟩ := j i
    exact ⟨z.metadata,fun l => (reused z l).1,(reused z (fun _ => 0)).2⟩
  refine ⟨fun i => (Y i).2,fun i => (q i).2.1 _,?_⟩
  have t := paid_result X Y (fun i => (q i).1) (fun i => (q i).2.2)
  exact (e.fst.pair ((e.snd.pair Paced.input.snd).seq (h.mono (fun i => price_le_drive _ _ _ _ _)))).thenPaid
    (t.mono (fun i => work_le_price _ _ _ _ _))

end

end

end NR53.Branched.Window.Wide
