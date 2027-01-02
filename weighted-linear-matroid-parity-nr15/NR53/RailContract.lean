import NR53.SoraSource
import NR53.SoraCore
import NR53.BundleBatchEvent
import NR53.Visibility
import NR53.AvocetData
import NR53.MurreTop
import NR53.SparseCardRebase

/-! All choices of ranks and resolution occur only in the logical witness for an event. -/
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
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable {a₀ : TagTable} {g₉ : Log.Book} {ν : Fin n → ℕ}
  {S₀ S₂ labels ps ps' entries : Mem ℕ}
variable {a₁ a₂ : Filing} {f₀ : Reserve.Shelf}
  {d₁ : Drawer F}
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ζ : Pocket F} {raw : Mem (Pile F)} {z₀ : Layers} {bs : Borders.Lines}
  {order₉ : Bins} {r₆ : Filled F} {read : Peek F}
  {D₆ M₉ A₉ B₉ L₉ C₉ K₉ : ℕ} {x₀ : Cabinet F}
variable {clock₀ : PriceClock} {r₈ : PinnedOut F} {E₉ : ℕ}
variable {s₉ : TimedOut F} {p₉₀ : GroupPanel F}
variable {ρ₀ : Fin n → ℕ} {level₀ steps₀ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {r₉ : ControlOut F}
variable {v₇ : Continuation F} {al : Alert F} {dim₀ : ℕ}

def Carries.logical (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (z : Notified w dim₀ al) (rule : w.Conforms base₀)
    (cap : slotSafe level₀ steps₀ n v₇) : EventData w :=
  ⟨z.events.choose,al.2.1,level₀,v₇.1.1,T₀,al.1.2,dim₀,base₀,
    oldRead (referenceAt v₇.2.2.1 v₇.2.1.1.1.1),a.timed.choose,ρ₀,a.schedule.choose,
    (visible_resolution w.afterHubs).choose,a.ranked,a.schedule.choose_spec,a.inj,
    a.timed.choose_spec,z.events.choose_spec,a.file,runway_base cap,z.grid,rule,a.peaks.memo⟩

def Carries.environment (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (z : Notified w dim₀ al) (rule : w.Conforms base₀)
    (cap : slotSafe level₀ steps₀ n v₇) : w.ScanEnv :=
  { (a.logical z rule cap).env with
    saved := referenceAt v₇.2.2.1 v₇.2.1.1.1.1
    pins := v₇.2.2.1.2.1
    memo := a.peaks.memo
    peak := a.peaks.peak }

theorem Carries.opening (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (z : Notified w dim₀ al) (rule : w.Conforms base₀)
    (cap : slotSafe level₀ steps₀ n v₇) :
    Opening (a.environment z rule cap) v₇.1.2 al.2.2.2.2 :=
  ⟨a.tips,z.roots,rfl,runway_base cap,w.log_capacity⟩

theorem Carries.directed (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (z : Notified w dim₀ al) (rule : w.Conforms base₀)
    (cap : slotSafe level₀ steps₀ n v₇) (q : Along w x₀ D₆) :
    InOrder w x₀ D₆ ((a.environment z rule cap).sourceKit al.2.2.2.1 v₇.2.1.1
      (Borders.directory (BranchOrder.chart n x₀) D₆)) :=
  source_ready _ z.headers a.regime q.initial q.present q.stable q.rows q.bounded q.short

/-! Taking the continuation out of a completed event is a fixed sequence of projections and pairs. -/
def recover (F : Type) : Code F (ControlOut F) (Continuation F) :=
  (.pair (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst))))))))))
      (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .snd .snd)))))))
    (.pair (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd .fst)))))
        (.seq .fst (.seq .fst (.seq .fst .snd))))
      (.pair (.seq .fst (.seq .fst .snd))
        (.pair (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd (.seq .fst (.seq .fst (.seq .snd .fst)))))))))))))))
          (.pair (.seq .fst .snd)
            .snd)))))

theorem recover_run (o : ControlOut F) : (recover F).run o = (extractNext o,0) := by
  simp only [recover,Code.run,Nat.zero_add]
  rfl

abbrev ScanPlan := (ℕ × ℕ) × (ℕ × ℕ × ℕ) × Mem ℕ × Borders.Lines
abbrev ScanJob (F : Type) := ScanPlan × Alert F × Continuation F

def scheme (n J dim : ℕ) (x₀ : Cabinet F) (d : ℕ) (base : Mem ℕ) : ScanPlan :=
  ((n,x₀.1.1.1.1.1.2),(J,logFactor n,dim),base,Borders.directory (BranchOrder.chart n x₀) d)

def unitPrice (n J dim : ℕ) :=
  explicitRate (logFactor n) J J dim + (J+2)

def deposit (w : Look R x P) (J dim C M A B D E : ℕ) (ρ : Fin n → ℕ) (T : Finset ℕ) :=
  occupied w (logFactor n) J (unitPrice n J dim) C M A B D E ρ T

def updateCost (x : Cabinet F) (n J dim size : ℕ) :=
  renewal x.1.1.1.1.1.2 (logFactor n) size (ratePairs n x) (unitPrice n J dim)

theorem updateCost_pos (x : Cabinet F) (n J dim size : ℕ) :
    0 < updateCost x n J dim size := by
  have a : 0 < unitPrice n J dim := by unfold unitPrice; omega
  unfold updateCost renewal
  positivity

/-! An inductive event preserves the data needed by the next invocation and pays the next potential at exactly the same prices. -/
section

def Moved (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (J dim C M K A B D E steps : ℕ) (base : Mem ℕ) (al : Alert F)
    (ρ : Fin n → ℕ) (S : Finset ℕ) (o : Continuation F × ℕ) :=
  ∃ v T, Carries y J base (w.nextOrder y v) T o.1 ∧ slotSafe J steps n o.1 ∧
    o.2 + deposit y J dim C M A B D E (w.nextOrder y v) T ≤
      deposit w J dim C M A B D E ρ S + K*updateCost x n J dim al.2.1.1 ∧
    ∃ Z u b k, w.Timetable ρ Z ∧ w.Entire ρ Z n u v b k

include y in
theorem to_moved (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (z : Notified w dim₀ al) (rule : w.Conforms base₀)
    (cap : slotSafe level₀ (steps₀+1) n v₇)
    (g : Progress (a.environment z rule cap) y C M₉ K A₉ B₉ C₉ K₉ steps₀ (r₉,τ))
    (h : k ≤ E₉) :
    Moved w y level₀ dim₀ C M₉ (K+E₉) A₉ B₉ C₉ K₉ steps₀ base₀ al ρ₀ T₀
      (extractNext r₉,k+τ) := by
  obtain ⟨v,T,p,s,d,u,b,l,e⟩ := g
  refine ⟨v,T,p,s,?_,_,u,b,l,a.schedule.choose_spec,e⟩
  let t := updateCost x n level₀ dim₀ al.2.1.1
  have h' : k ≤ E₉*t := h.trans (Nat.le_mul_of_pos_right _ (updateCost_pos ..))
  rw [Nat.add_mul,Nat.add_assoc,Nat.add_comm k,← Nat.add_assoc]
  exact Nat.add_le_add d h'

end

/-! An event reads the external notification and the tables returned by the preceding step. -/
def presentJob (a : ScanJob F) : LeafIn F :=
  let p := a.1
  let e := a.2.1
  let v := a.2.2
  let l := v.2.1.1
  let s := v.2.2.1
  let z := v.2.2.2
  (((((p.1.2,p.2.2.2),e.2.2.2.1,l),(((p.1,e.1.1),v.2.1.2,p.2.2.1),
    (e.1.2,p.2.1.2.2),e.2.1),(referenceAt s l.1.1,s.2.1),v.1.2,e.2.2.2.2),s.1,s.2.2),
    ((p.2.1.1,v.1.1),p.2.1.2.1,e.2.2.1,z.1),z.2)

theorem fixed_presentJob (F : Type) [Field F] [DecidableEq F] :
    Fixed F (presentJob (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=ScanJob F)
  have p := a.fst
  have e := a.snd.fst
  have v := a.snd.snd
  have l := v.snd.fst.fst
  have s := v.snd.snd.fst
  have z := v.snd.snd.snd
  have head := (p.fst.snd.pair p.snd.snd.snd).pair (e.snd.snd.snd.fst.pair l)
  have x := (p.fst.pair e.fst.fst).pair (v.snd.fst.snd.pair p.snd.snd.fst)
  have b := x.pair ((e.fst.snd.pair p.snd.fst.snd.snd).pair e.snd.fst)
  have r := (fixed_referenceAt s l.fst.fst).pair s.snd.fst
  have m := head.pair (b.pair (r.pair (v.fst.snd.pair e.snd.snd.snd.snd)))
  have j := (p.snd.fst.fst.pair v.fst.fst).pair (p.snd.fst.snd.fst.pair (e.snd.snd.fst.pair z.fst))
  exact (m.pair (s.fst.pair s.snd.snd)).pair (j.pair z.snd)

/-! The logical input and the physical projection of the stored handles agree, including the grid dimensions. -/
theorem presented (a : Carries w level₀ base₀ ρ₀ T₀ v₇)
    (z : Notified w dim₀ al) (rule : w.Conforms base₀)
    (cap : slotSafe level₀ steps₀ n v₇) (q : Along w x₀ D₆) :
    presentJob (scheme n level₀ dim₀ x₀ D₆ base₀,al,v₇) =
      (a.environment z rule cap).leafIn v₇.1.2 al.2.2.2.2 al.2.2.2.1 v₇.2.1.1
        (Borders.directory (BranchOrder.chart n x₀) D₆)
        v₇.2.1.2 v₇.2.2.1.1 v₇.2.2.1.2.2 v₇.2.2.2.2.1 v₇.2.2.2.2.2 := by
  have shape : (n,x.1.1.1.1.1.2) = (litData (hopBack x).1.1).1 :=
    Prod.ext w.next.root.lit.length.symm rfl
  dsimp only [presentJob,scheme]
  rw [q.rows,shape,z.source,z.delay,a.keys]
  rfl

/-! An external event provides the plate, source, notifications and current pile tops. The order and memo are supplied by the running scan. -/
structure Scheduled (w : Look R x P) (dim : ℕ) (r : Alert F) : Prop
    extends Notified w dim r where
  coeff : ReadsCoeff w r.2.2.2.1

structure Scanner (F : Type) [Field F] [DecidableEq F] where
  code : Code F (ScanJob F) (Continuation F)
  C : ℕ
  M : ℕ
  K : ℕ
  A : ℕ
  B : ℕ
  D₁ : ℕ
  E : ℕ
  pos : 0 < C
  advance : ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {J dim d t : ℕ} {base : Mem ℕ} {ρ : Fin n → ℕ} {S : Finset ℕ} {v : Continuation F}
      {x₀ : Cabinet F} {al : Alert F},
    Carries w J base ρ S v → Scheduled w dim al → w.Conforms base →
    slotSafe J (t+1) n v → Along w x₀ d → n ≤ 2^J →
    ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
    Moved w y J dim C M K A B D₁ E t base al ρ S
      (code.run (scheme n J dim x₀ d base,al,v))

theorem available_proof (w : Look R x P) :
    (∃ ζ : Pocket F, Denotes x n ζ) ∧ Nonempty (Held.Frame F) := by
  let : Inhabited F := ⟨0⟩
  exact ⟨⟨_,denotes_rebased x w.state.root.data.length default⟩,
    ⟨(default,Windows.Pending.start (fun _ _ => 0),Held.straight,Held.straight)⟩⟩

end NR53.Front.Look.ScanEnv
