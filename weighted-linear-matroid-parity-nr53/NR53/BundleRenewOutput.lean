import NR53.BundleScanTrace
import NR53.LadderHighestRank
import NR53.BusyRankStart
import NR53.BundleScanBudget
import NR53.LadderSavedParents

/-! A narrow survivor has the same unique hub before the current and following cuts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)

theorem remains_passive (a : w.guide.active i) (h : ¬w.opening (w.parts.ofAxis i))
    (p : w.afterHubs.ofAxis axis = w.afterHubs.ofAxis i)
    (q : ¬y.res.full (w.afterHubs.ofAxis axis))
    (s₀ : y.guide.velocity axis = 1) (z : y.guide.active (w.childHub axis)) :
    w.guide.velocity axis = 1 := by
  have l := mt (w.grows y axis) (mt (y.guide.hot axis).mp q)
  have e := w.parent_of_child p
  have eq : w.guide.stage.pin axis = w.guide.stage.pin i := congrArg Subtype.val e
  have f : w.guide.stage.level axis = w.guide.stage.level i := by
    rw [← w.guide.stage.common axis,eq,w.guide.stage.common]
  obtain ⟨k,r⟩ := w.low_active a (by rwa [← f])
  have link : w.childHub axis = w.guide.stage.pin axis :=
    (w.peel.trivial axis (e.symm ▸ h)).2.1
  have ne : w.guide.stage.pin axis ≠ axis := by
    intro b
    rw [link,b,← y.guide.falls,s₀] at z
    contradiction
  rw [w.guide.speed,f,k]
  simp [ne]

theorem award_same (e : w.guide.velocity axis = 1) :
    c.award axis.val = c.base axis.val := by
  rw [award,w.award_read c.valid,w.award_passive c.base e]

/-! An earlier contact at a surviving passive axis cannot outrank the physical pin selected by the scan. -/
theorem old_dominates (s : w.Stops c.ρ c.Z (c.ρ i) a₀ b)
    (a : w.guide.active i) (h : ¬w.opening (w.parts.ofAxis i))
    (off : ¬(a₀.M (w.afterHubs.ofAxis i)).live)
    (p : w.parts.ofAxis axis = w.parts.ofAxis i) (pass : w.guide.velocity axis = 1)
    (pins : c.pins (w.guide.stage.pin i).val = d.val)
    (e : Heard w.afterData a₀.L a₀.order axis) :
    c.award axis.val ≤ c.award d.val := by
  have g := (w.state_at c.ranked c.schedule c.V s).1
  have win := w.cut_window c.schedule g s.done
  have before : w.BeforePart c.ρ (c.ρ i) axis := by
    rw [BeforePart,p]
    exact w.before_dead g.frame win h off
  have unchanged : w.Unchanged a₀ axis := by
    intro t y _
    rw [w.survives (p.symm ▸ h),dot_axis]
  obtain ⟨j,f,t,b,r⟩ := c.memo.largest axis _ before ⟨i,a,lt_add_one _,p.symm⟩ pass
    (w.unlift before unchanged pass win e)
  obtain ⟨z,_,v,u,k⟩ := c.peak j ⟨t,r⟩
  have eq : w.guide.stage.pin j = w.guide.stage.pin i := congrArg Subtype.val (f.symm.trans p)
  rw [eq,pins] at u
  obtain rfl : d = z := Fin.ext u
  rw [award_same pass,award_same v.1]
  exact b.trans k

/-! The first ordinary wake uses the recorded old pin, and occurs while the list of eligible postings is quiet. -/
theorem memo_wake (h : ¬w.opening (w.parts.ofAxis i))
    (off : ¬(a₀.M (w.afterHubs.ofAxis i)).live)
    (p : w.parts.ofAxis d = w.parts.ofAxis i)
    (g : w.UsesMemo c.old c.pins names i a₀ (a₀.wakeAt w.afterHubs d t r₀)) :
    c.pins (w.guide.stage.pin i).val = d.val := by
  obtain ⟨j,z,r,q,m⟩ := g off
  have a := congrArg (fun v => (v.M (w.afterHubs.ofAxis i)).pin) m
  dsimp only [Delayed.Desk.wakeAt] at a
  rw [← w.same_child h p,wake_here,w.same_child h p,← w.same_child h r,wake_here] at a
  exact q.trans (congrArg Fin.val (show d = j from a).symm)

theorem memo_entry (a : w.guide.active i) (h : ¬w.opening (w.parts.ofAxis i))
    (off : ¬(a₀.M (w.afterHubs.ofAxis i)).live)
    (p : w.parts.ofAxis d = w.parts.ofAxis i) (pass : w.guide.velocity d = 1)
    (f : Delayed.First w.afterData a₀.L a₀.order d t r₀) :
    w.Entry (w.eligible c.ρ c.Z (c.ρ i+1)) a₀ d t r₀ := by
  have r : ¬ w.guide.active d := by rw [← w.guide.falls,pass];decide
  exact ⟨⟨⟨i,a,lt_add_one _,p.symm⟩,fun v => (r v).elim⟩,fun v => r v.2,
    by rwa [w.same_child h p],f⟩

/-! Ordinary ranks preserve the old contact bound for every passive axis of a surviving narrow group. -/
theorem normal_highest
    (eq : ¬y.res.full (w.afterHubs.ofAxis axis))
    (s₀ : y.guide.velocity axis = 1) (z : y.guide.active (w.childHub axis))
    (lt : c.ρ i < n) (s : w.Stops c.ρ c.Z (c.ρ i) a₀ b)
    (a : w.guide.active i) (h : ¬w.opening (w.parts.ofAxis i))
    (start : w.OrdinaryStart i a₀ b₀ k) (g : w.UsesMemo c.old c.pins names i a₀ b₀)
    (path : Delayed.Chain w.afterHubs (w.eligible c.ρ c.Z (c.ρ i+1)) w.fixedOld a₀ b₀ k)
    (pr : w.Process (w.eligible c.ρ c.Z (c.ρ i+1)) c.award b₀ v₀ t j)
    (p : w.HighestPast a₀ c.award axis) : w.HighestPast v₀ c.award axis := by
  have good := w.lift_cut c.ranked c.schedule (w.state_at c.ranked c.schedule y.res s).1 s.done
  have f := w.narrow_access (ρ:=c.ρ) (Z:=c.Z) (N:=c.ρ i) y eq
  rw [nextSet,ite_eq_left lt] at f
  rcases start with ⟨rfl,rfl,_⟩|⟨rfl,off,d,t',u,pd,pass,first,rfl⟩
  · exact Process.highest w pr good eq f p
  by_cases v : w.afterHubs.ofAxis axis = w.afterHubs.ofAxis d
  · have pe := v.trans (w.same_child h pd)
    have ma := remains_passive y a h pe eq s₀ z
    have pin := memo_wake h off pd g
    have q := Process.woke w pr good (v ▸ eq) (memo_entry a h off pd pass first)
      (w.dead_quiet c.inj h s.done off)
    intro _
    rw [childHub,v,q.2.1]
    exact ⟨q.1,fun r => old_dominates s a h off (w.parent_of_child pe) ma pin (q.2.2 _ r)⟩
  apply Process.highest w pr (path.good good) eq f
  apply HighestPast.stay w p good eq path
  simp only [Delayed.Desk.wakeAt,wake_away v,imp_self]

/-! Induct on the combined sparse playback to control the pin of every passive narrow group needed by the next scan. -/
theorem played_highest (q : w.Entire c.ρ c.Z n v₁ d₀ b k)
    (eq : ¬y.res.full (w.afterHubs.ofAxis axis))
    (s₀ : y.guide.velocity axis = 1) (z : y.guide.active (w.childHub axis))
    (r : w.Playback c.ρ c.Z c.award c.old c.pins a₀ v₀ j)
    (p : w.HighestPast a₀ c.award axis) : w.HighestPast v₀ c.award axis := by
  induction r with
  | idle => exact p
  | join _ _ s t => exact t (s p)
  | normal l s a h o g m v => exact normal_highest y eq s₀ z l s a h o g m v p
  | visit l s pr =>
    have g := w.bin_good c.ranked c.schedule y q l s
    exact Process.highest w pr g eq (w.narrow_access y eq) p

theorem Scanned.highest (run : Scanned u s d₀ T t e j m l) (h : u.N = 0)
    (first : y.FirstIn (w.nextOrder y d₀) axis root)
    (pass : y.guide.velocity axis = 1) (eq : ¬y.res.full (w.afterHubs.ofAxis axis)) :
    w.HighestPast d₀ c.award axis := by
  obtain ⟨v,b,k,q⟩ := run.complete.1
  have act := first.active
  rw [(w.narrow_leader c.ranked c.schedule y q first eq).1] at act
  apply played_highest y q eq pass act run.played
  have st := u.rest.stop
  rw [h] at st
  rw [at_zero st]
  exact fun l => (Nat.lt_irrefl 0 l).elim

/-! Read the completed sparse desk as an office and classify the next ranking without allocating new desk state. -/
section
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}

def office (c : w.ScanEnv) (s : Pause F) := asOffice c.chart s.1.1
def fresh (c : w.ScanEnv) := setup (hopBack x) n c.β
def indexMap (c : w.ScanEnv) (s : Pause F) := rankMap c.fresh (c.office s).1.1

theorem Scanned.office_ok (p : Scanned u s d₀ T t e j m l) :
    Reserve.Implements w.afterHubs (c.office s) c.β d₀ := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  obtain ⟨_,a⟩ := p.complete.2.1
  exact w.as_office (w.scan_good c.ranked c.schedule c.V z).1.frame a c.valid

theorem Scanned.ranking (p : Scanned u s d₀ T t e j m l) :
    let r := w.nextOrder y d₀
    let m := c.indexMap s
    Function.Injective r ∧ Ranked y.guide r ∧
    y.Ranks r m.2.2.1 ∧ (∃ Z', y.Timetable r Z') ∧
    (∀ i, y.guide.active i → (m.1 i.val = true ↔ i ∈ y.guide.needed d₀.L)) ∧
    (∀ i, m.2.1 i.val = y.rekey (y.guide.layout d₀.L d₀.order n Fin.val) i) := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  have e := p.office_ok.writes.toCurrent
  have g := w.has_rank c.ranked c.schedule y z
  have d := y.indexed g.1 g.2
  exact ⟨d.1,d.2.2.1,fun i _ =>
    ⟨w.rankMap_at c.ranked c.schedule y z e _ i,d.2.1 i⟩,d.2.2.2,
    fun _ a => w.need_at y e a,w.key_at c.ranked c.schedule y z e _⟩

/-! Local obligations on normalization labels and the values of extra contacts. These suffice even for on-demand evaluation. -/
structure Accurately (v : Delayed.Desk F w.peel.Tops (Fin n)) (order : RankMap)
    (extras : Mem Recall.Label) : Prop where
  cut : ∀ i : Fin n, y.guide.active i →
    order.2.1 i.val + 2 = (Recall.tag y.guide v.L v.order i).1
  minima : ∀ i : Fin n, MinOf (Extras y.guide v.L v.order i) (extras i.val)

/-! Both old and higher-priority contacts return the first parent in the renewed order. -/
section

def response (c : w.ScanEnv) (s : Pause F) (order : RankMap) (extras : Mem Recall.Label) (i : ℕ) :=
  Recall.answerAt c.fresh order c.award (c.office s) extras i

theorem Scanned.response_at (run : Scanned u s d₀ T t e j m l)
    (order : RankMap) (extras : Mem Recall.Label) (i : Fin n) :
    let b := d₀.M (w.afterHubs.ofAxis i)
    c.response s order extras i.val =
      if Chosen y.guide d₀.M i then
        sooner (mainLabel n b.time (c.office s).1.2.1) (extras i.val)
      else if c.award b.pin.val < c.award i.val then
        Recall.limit (order.2.1 (w.childHub i).val + 2) (extras i.val) else Recall.none := by
  have p : (contact (hopBack x)).1.2.1 i.val = (w.childHub i).val := w.next.root.lit.hub _
  have g := run.office_ok.card_eq i
  simp only [response,answerAt,Recall.resolve,fresh,setup,g,title,Bool.or_eq_true,
    decide_eq_true_eq,Fin.val_inj,p,y.view.full,Chosen]
  split
  · rename_i h
    exact (ite_eq_left h).symm
  · rename_i h
    exact (ite_eq_right h).symm

variable (valid : Accurately y d₀ order extras)
  (run : Scanned u s d₀ T t e j m l) (first : y.FirstIn (w.nextOrder y d₀) axis root)
  (pass : y.guide.velocity axis = 1)
include valid run first pass

theorem Scanned.selected (q : Chosen y.guide d₀.M axis) :
    Answer y.guide d₀.L d₀.order axis root (c.response s order extras axis.val) ∧
    (c.response s order extras axis.val).2 ≠ 0 := by
  obtain ⟨_,_,_,z⟩ := run.complete.1
  rw [run.response_at y,ite_eq_left q]
  exact combine_old run.office_ok (w.scan_closed c.ranked c.schedule y.res z).1
    pass q first.active first.same (valid.minima axis)

theorem Scanned.larger (h : u.N = 0) (q : ¬Chosen y.guide d₀.M axis)
    (b : c.award (d₀.M (w.afterHubs.ofAxis axis)).pin.val < c.award axis.val) :
    Answer y.guide d₀.L d₀.order axis root (c.response s order extras axis.val) := by
  obtain ⟨_,_,_,z⟩ := run.complete.1
  have eq : ¬y.res.full (w.afterHubs.ofAxis axis) := fun t => q (.inl t)
  have p := run.highest y h first pass eq
  rw [run.response_at y,ite_eq_right q,ite_eq_left b,
    ← (w.narrow_leader c.ranked c.schedule y z first eq).1,valid.cut root first.active]
  exact combine_new (w.scan_closed c.ranked c.schedule y.res z).1 (valid.minima axis)
    (w.below_pin c.ranked c.schedule y z first eq p b)

end

/-! Any implementation of the per-axis responses produces the exact memo guarantee for the next order. -/
def stored (c : w.ScanEnv) (s : Pause F) (order : RankMap) (extras : Mem Recall.Label) :=
  tab 0 n (fun i => (c.response s order extras i).2)

theorem stored_at (i : Fin n) :
    c.stored s order extras i.val = (c.response s order extras i.val).2 :=
  tab_in 0 (fun k => (c.response s order extras k).2) i.isLt

theorem Scanned.saved (run : Scanned u s d₀ T t e j m l)
    (valid : Accurately y d₀ order extras) (h : u.N = 0) :
    y.Memorized (w.nextOrder y d₀) c.award (c.stored s order extras) := by
  obtain ⟨_,_,_,z⟩ := run.complete.1
  constructor
  · intro i N p d e k
    obtain ⟨j,r,rfl⟩ := y.first_in p d
    rw [stored_at] at k ⊢
    refine w.answer_code c.ranked c.schedule y z r e ?_ k
    by_cases q : Chosen y.guide d₀.M i
    · exact (run.selected y valid r e q).1
    apply run.larger y valid r e h q
    by_contra f
    rw [run.response_at y,ite_eq_right q,ite_eq_right f] at k
    exact k rfl
  intro i N p d e t
  obtain ⟨j,r,rfl⟩ := y.first_in p d
  by_cases q : Chosen y.guide d₀.M i
  · exact ⟨i,rfl,e,le_rfl,by rw [stored_at];exact (run.selected y valid r e q).2⟩
  by_cases f : c.award (d₀.M (w.afterHubs.ofAxis i)).pin.val < c.award i.val
  · refine ⟨i,rfl,e,le_rfl,?_⟩
    rw [stored_at]
    exact w.answer_exists c.ranked c.schedule y z r e (run.larger y valid r e h q f) t
  obtain ⟨a,b,g⟩ := w.narrow_chosen c.ranked c.schedule y z r (fun v => q (.inl v))
  refine ⟨_,a,b,le_of_not_gt f,?_⟩
  rw [stored_at]
  exact (run.selected y valid (FirstIn.replace y r a) b g).2

end

end NR53.Front.Look.ScanEnv
