import NR53.TernInstall
import NR53.TernSource
import NR53.TernCost
import NR53.MagpieCode
import NR53.CootSource

/-! Replace one component of the manual while retaining all other components. -/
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
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}
open Reserve.Borders
variable {x₀ : Cabinet F} {D₆ : ℕ} {i₆ j₆ k₆ : Fin n}
  {b₆ : Borders.Task F} {f₆ : Fin n → Fin n} {A₆ : Finset (Fin n)}
  {z₆ : Reserve.Shelf}
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}
variable {j₇ : Fin n} {a₇ : Kit F} {b₇ : Borders.Board}
variable {bs : Borders.Lines} {a₈ : Kit F} {C₈ C₉ : ℕ}
variable {order₉ : Bins} {r₉ : w.Docket} {x₉ : Fin n} {N₉ D₉ : ℕ}

def patchStages (z : StartParts F) (B : Bins) : StartParts F :=
  let a := z.1.1.1
  ((((a.1,a.2.1,B,a.2.2.2),z.1.1.2),z.1.2),z.2)

def patchInputs (u : Middle F) : PageIn :=
  (u.1.1.1.1.2.2.1,u.1.2.2.1,u.2.1,u.2.2.1)

def filedStage (z : StartParts F) :=
  patchStages z (pageUpdate (patchInputs (z,releaseFiles (pulling z))))

theorem fixed_patchStages : Fixed F (fun z : Middle F × Bins => patchStages z.1.1 z.2) := by
  have a := Fixed.var (F:=F) (X:=Middle F × Bins)
  have u := a.fst.fst
  have v := u.fst.fst.fst
  exact (((v.fst.pair (v.snd.fst.pair (a.snd.pair v.snd.snd.snd))).pair
    u.fst.fst.snd).pair u.fst.snd).pair u.snd

theorem fixed_patchInputs : Fixed F (patchInputs (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=Middle F)
  exact a.fst.fst.fst.fst.snd.snd.fst.pair (a.fst.snd.snd.fst.pair
    (a.snd.fst.pair a.snd.snd.fst))

/-! Sequential cost of editing only the child lists of the visited keys. -/
theorem filed_program (F : Type) [Field F] [DecidableEq F] :
    ∃ C : ℕ, Computes F (filedStage (F:=F)) (fun z => C*beforeFee z) := by
  obtain ⟨p,C,g⟩ := release_program F
  obtain ⟨q,D,h⟩ := page_update_program F
  have a : Computes F (releaseFiles (F:=F)) (fun z => C*visitsCost z) := ⟨p,g⟩
  have b : Computes F pageUpdate (fun z => D*(z.2.2.2.1+1)) := ⟨q,h⟩
  obtain ⟨u,r⟩ := fixed_pulling (F:=F)
  obtain ⟨v,s⟩ := fixed_patchInputs (F:=F)
  obtain ⟨m,t⟩ := fixed_patchStages (F:=F)
  have l := (Computes.var.pair (r.seq a)).seq ((Computes.var.pair (s.seq b)).seq t)
  refine ⟨u+v+m+C+D,l.mono ?_⟩
  intro z
  change 0 + (u+C*visitsCost (pulling z)) +
    (0+(v+D*((releaseFiles (pulling z)).2.1.1+1))+m) ≤ _
  unfold beforeFee
  generalize visitsCost (pulling z) = i
  generalize (releaseFiles (pulling z)).2.1.1 = j
  simp only [add_mul,mul_add,mul_one,zero_add]
  omega

/-! The event takes the old child lists and derives the new scan environment. -/
def withDocket (c : w.ScanEnv) (r : w.Docket) : w.ScanEnv := { c with docket := r }

theorem Opening.withDocket (p : Opening c tips roots) (r : w.Docket) :
    Opening (c.withDocket r) tips roots :=
  ⟨p.heads,p.list,p.shape,p.room,p.links⟩

def prePages (c : w.ScanEnv) (tips : Mem ℕ) (roots : Ids) (raw : Mem (Pile F))
    (z : Layers) (bs : Borders.Lines) (B : Bins) : PreScan F :=
  (((x.1.1.1.1.1.2,bs),raw,z),(((c.chart.1,c.chart.2.2.2),c.book.1,B,c.base),
    (c.plate,c.dim),c.events),(c.saved,c.pins),tips,roots)

theorem passed_pages (r : InOrder w x₀ D₆ (c.sourceKit raw z₀ bs))
    (p : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (tips : Mem ℕ) (B : Bins) :
    beforePass (c.prePages tips roots raw z₀ bs B)
        (Borders.sheet (c.sourceKit raw z₀ bs) roots) =
      patchStages ((c.withSheet r p).stageInput tips roots raw z₀.1 z₀.2) B := by
  unfold beforePass
  rw [r.mask p b]
  rfl

def releasedBook (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) (a : LiveGroups w.guide.stage.pin a₃)
    (p : Companions n a₃.1 order₉) : w.Docket :=
  let l := a.split c.rule c.outline h.list b t
  childBook l.1 (companion_release a.toFiled l.1.toFiled l.2 p)

theorem released_eq (h : Opening c tips roots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) (a : LiveGroups w.guide.stage.pin a₃)
    (p : Companions n a₃.1 order₉) (q : SortedSides) :
    filedStage (patchStages (c.stageInput tips roots raw a₃ q) order₉) =
      (c.withDocket (releasedBook h b t a p)).stageInput tips roots raw a₃ q := rfl

end NR53.Front.Look.ScanEnv
