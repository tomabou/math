import NR53.DuskPacket
import NR53.DuskFuel

/-! Constructing the scan packet only requires projections plus the empty grid. -/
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
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}

theorem fixed_pulling : Fixed F (pulling (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=StartParts F)
  have r := a.fst.fst.snd.snd.snd.fst
  exact a.snd.snd.fst.pair (a.snd.fst.pair
    (r.fst.pair (r.snd.pair a.fst.snd.snd.snd)))

theorem fixed_lightUp : Fixed F (lightUp (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Middle F)
  have t := a.fst.fst.fst.fst
  have p := a.fst.snd.snd
  exact ((t.fst.fst.snd.pair (p.fst.fst.pair a.snd.fst.fst)).pair
    (p.fst.pair t.snd.fst.fst.snd)).pair (p.snd.pair a.snd.snd.fst)

theorem fixed_rebuild : Fixed F (fun z : Middle F × SortedSides =>
    (z.1.2,rebuild z.1.1.1 z.1.2.1 z.2)) := by
  have a := Fixed.var (F:=F) (X:=Middle F × SortedSides)
  have b := a.fst.fst.fst.fst
  have r := a.fst.snd
  have data := b.fst.fst.fst.pair
    (r.fst.fst.pair (((Fixed.lit (0:F)).empty.empty).pair b.fst.fst.snd))
  exact r.pair (((data.pair b.fst.snd).pair (b.snd.fst.pair
    (b.snd.snd.fst.pair (a.snd.snd.pair b.snd.snd.snd)))).pair a.fst.fst.fst.snd)

/-! The split and passive directory are computed once and fed into a fresh scan packet. -/
def beforeFee (z : StartParts F) :=
  visitsCost (pulling z) + (releaseFiles (pulling z)).2.1.1 + 1

theorem before_program (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, Computes F (beforeRun (F:=F)) (fun z => C*beforeFee z) := by
  obtain ⟨p,C,g⟩ := release_program F
  obtain ⟨q,D,h⟩ := repaint_program F
  have a : Computes F (releaseFiles (F:=F)) (fun z => C*visitsCost z) := ⟨p,g⟩
  have b : Computes F Reserve.Strand.repaint (fun z => D*(3*z.2.2.1+1)) := ⟨q,h⟩
  obtain ⟨u,r⟩ := fixed_pulling (F:=F)
  obtain ⟨v,s⟩ := fixed_lightUp (F:=F)
  obtain ⟨m,t⟩ := fixed_rebuild (F:=F)
  have l := (Computes.var.pair (r.seq a)).seq ((Computes.var.pair (s.seq b)).seq t)
  refine ⟨u+v+m+C+3*D,l.mono ?_⟩
  intro z
  change 0 + (u+C*visitsCost (pulling z)) +
    (0+(v+D*(3*(releaseFiles (pulling z)).2.1.1+1))+m) ≤ _
  unfold beforeFee
  generalize visitsCost (pulling z) = i
  generalize (releaseFiles (pulling z)).2.1.1 = j
  simp only [add_mul,mul_add,mul_one,mul_assoc,zero_add]
  nlinarith

/-! The scan environment may replace its directory by any verified enumeration of the same sets. -/
def withDir (c : w.ScanEnv) (v : Bundle.Directory) (a : w.Roster v) : w.ScanEnv :=
  { c with directory := v, roster := a }

theorem Opening.withDir (p : Opening c tips roots) (a : w.Roster u₄) :
    Opening (c.withDir u₄ a) tips roots :=
  ⟨p.heads,p.list,p.shape,p.room,p.links⟩

def stageInput (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids)
    (raw : Mem (Pile F)) (a : Filing) (q : SortedSides) : StartParts F :=
  (c.extractPlan tips roots,raw,a,q)

def onRelease (c : w.ScanEnv) (roots : Ids) (raw : Mem (Pile F)) (a : Filing) :=
  releaseFiles (openPacket a raw c.top c.lit roots)

def onLight (c : w.ScanEnv) (roots : Ids) (raw : Mem (Pile F)) (a : Filing)
    (q : SortedSides) :=
  let z := c.onRelease roots raw a
  repaint (transition x.1.1.1.1.1.2 a z.1 a c.tree q z.2.1)

theorem in_release (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) (a : LiveGroups w.guide.stage.pin a₃)
    (d : SortedFor w w.guide.stage.pin u₈) :
    w.Roster (c.onLight roots raw a₃ u₈).2 := by
  obtain ⟨g,v⟩ := a.split c.rule c.outline h.list b t
  exact during_roster (in_child d a.toFiled (access_log c.file) g.toFiled v).2

/-! Even the padded addresses in the child label vector are determined by the computation. -/
theorem rebuilt_packet (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) (a : LiveGroups w.guide.stage.pin a₃)
    (d : SortedFor w w.guide.stage.pin u₈) (k : c.chart = litData (hopBack x).1.1) :
    let v := c.withDir _ (in_release h b t a d)
    beforeRun (c.stageInput tips roots raw a₃ u₈) =
      (c.onRelease roots raw a₃,v.pack tips roots) := by
  have u := (a.split c.rule c.outline h.list b t).1
  have e : (c.onRelease roots raw a₃).1.1 = c.chart.2.1 :=
    u.identity.trans (congrArg (fun z => z.2.1) k.symm)
  have r : c.chart.1.2 = x.1.1.1.1.1.2 := by rw [k];rfl
  have z : lightUp (c.stageInput tips roots raw a₃ u₈,c.onRelease roots raw a₃) =
      transition x.1.1.1.1.1.2 a₃ (c.onRelease roots raw a₃).1 a₃ c.tree u₈
        (c.onRelease roots raw a₃).2.1 := by
    unfold lightUp stageInput extractPlan
    dsimp only
    rw [r]
    rfl
  change (c.onRelease roots raw a₃,rebuild (c.extractPlan tips roots)
    (c.onRelease roots raw a₃).1 (repaint (lightUp
      (c.stageInput tips roots raw a₃ u₈,c.onRelease roots raw a₃)))) = _
  rw [z]
  let s := c.onLight roots raw a₃ u₈
  change (_,rebuild _ _ s) = _
  unfold rebuild
  dsimp only
  rw [e]
  rfl

/-! Uniform cost of producing the packet at an opening. -/
theorem before_price (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) (a : LiveGroups w.guide.stage.pin a₃) (q : SortedSides) :
    beforeFee (c.stageInput tips roots raw a₃ q) ≤ 2*(areaCost w+1) := by
  have m := (a.split c.rule c.outline h.list b t).2.length
  have g := open_fee a.toFiled c.rule c.outline h.list b raw
  change visitsCost (openPacket a₃ raw c.top c.lit roots) +
    (releaseFiles (openPacket a₃ raw c.top c.lit roots)).2.1.1 + 1 ≤ _
  unfold areaCost
  omega

theorem before_spec (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) (a : LiveGroups w.guide.stage.pin a₃)
    (d : SortedFor w w.guide.stage.pin u₈) (k : c.chart = litData (hopBack x).1.1)
    {p : Code F (StartParts F) (SplitState × Packet F)}
    (u : ∀ z, (p.run z).1 = beforeRun z ∧ (p.run z).2 ≤ C*beforeFee z) :
    let v := c.withDir _ (in_release h b t a d)
    let z := p.run (c.stageInput tips roots raw a₃ u₈)
    z.1 = (c.onRelease roots raw a₃,v.pack tips roots) ∧
      z.2 ≤ 2*C*(areaCost w+1) := by
  refine ⟨(u _).1.trans (rebuilt_packet h b t a d k), (u _).2.trans ?_⟩
  rw [mul_comm 2 C,mul_assoc]
  exact Nat.mul_le_mul_left _ (before_price h b t a _)

end NR53.Front.Look.ScanEnv
