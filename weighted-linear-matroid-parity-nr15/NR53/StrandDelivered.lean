import NR53.StrandJoined
import NR53.StrandBallot
import NR53.StrandDisplay
import NR53.StrandIntake
import NR53.CueValid

/-! Equivalence between physical corrections and the off-diagonal entries of the sealed scan. -/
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

theorem Scanned.edge (p : Scanned u s d₀ T t e j m l) :
    Edge d₀.L i i' ↔ Cue.bent s.1.1.1 i.val = true ∧ Reserve.Strand.other s.1.1.1 i.val = i'.val := by
  constructor
  · exact fun a => p.bent_of a.1 a.2.1 a.2.2
  rintro ⟨b,h⟩
  obtain ⟨z,i₁,r,v,g⟩ := p.bent_slot b
  have t : i₁ = i' := Fin.ext (r.symm.trans h)
  subst i₁
  exact ⟨z,v,g⟩

theorem Scanned.incident (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src)
    (k B : ℕ) :
    Reserve.occurs (Reserve.Strand.make s.1.1.1 B src).2 k ↔
      ∃ i : Fin n, i.val = k ∧ Endpoint d₀.L i := by
  rw [Reserve.Strand.list_spec]
  constructor
  · rintro ⟨j,a,b,g⟩
    let i : Fin n := ⟨j,h.bound _ a⟩
    obtain ⟨p',l,t,d,r⟩ := p.bent_slot (i:=i) b
    rcases g with y|y
    · exact ⟨i,y,l,.inl ⟨p',d,r⟩⟩
    · exact ⟨l,t.symm.trans y,i,.inr ⟨p',d,r⟩⟩
  rintro ⟨i,rfl,k,v|v⟩
  · have b := (p.edge.mp v).1
    exact ⟨_,h.seen i b,b,.inl rfl⟩
  obtain ⟨b,g⟩ := p.edge.mp v
  exact ⟨_,h.seen k b,b,.inr g⟩

theorem Scanned.components (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src)
    (g : Reserve.Strand.Joined s.1.1.1 src b₂') :
    Skew.Hubs.Strand.Partition d₀.L b₂' := by
  constructor
  · intro i j a
    obtain ⟨f,q⟩ := p.edge.mp a
    exact g.1 i (h.seen i f) f j q
  intro r t
  exact g.2 r (fun i _ l j m => t i j (p.edge.mpr ⟨l,m⟩))

theorem Scanned.compiled (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src)
    (r : logFactor n ≤ B₀) :
    let g := Reserve.Strand.make s.1.1.1 B₀ src
    Skew.Hubs.Strand.Partition d₀.L
      (fun i => Union.find g.1 B₀ i.val) := by
  obtain ⟨b,f,g⟩ := Reserve.Strand.joined (a:=s.1.1.1) (d:=src) r (by
    intro k a l
    let i : Fin n := ⟨k,h.bound _ a⟩
    obtain ⟨_,j,v,_⟩ := p.bent_slot (i:=i) l
    exact ⟨i.isLt,v.trans_lt j.isLt⟩)
  have d := p.components h g
  have u (i : Fin n) := f.get (n:=B₀) (by simpa using r) i
  dsimp only
  exact ⟨fun {i j} q => (u i).trans ((congrArg Fin.val (d.along q)).trans (u j).symm),
    fun f a i j z => d.exacts f a i j (Fin.ext ((u i).symm.trans (z.trans (u j))))⟩

/-! The incidence list represents each endpoint and its component independently of repetitions. -/
theorem Scanned.alignment (p : Scanned u s d₀ T t e j m l) (h : CoversBends s n src)
    (r : logFactor n ≤ B₀) :
    let g := Reserve.Strand.make s.1.1.1 B₀ src
    Reserve.Strand.Aligned d₀.L s.1.1.1 g.2 (Union.find g.1 B₀) :=
  ⟨p.compiled h r,fun k => p.incident h k B₀,p.stamp_pos⟩

/-! The ballot on the two-axis directions exactly reproduces the bits needed by the installer, without access to the next scan. -/
def disclose (x : Cabinet F) (s : Pause F) (d : Ids) (H : ℕ) :=
  Reserve.Strand.display s.1.1.1 H d x.1.1.1.1.1.2 (litData (hopBack x).1.1).2.1

theorem Scanned.bit_eq (p : Scanned u s d₀ T t e j m l)
    (h : CoversBends s n src) (r : logFactor n ≤ B₀) (a : Endpoint d₀.L i) :
    Reserve.Strand.decideAt (disclose x s src B₀) i.val =
      oldAt (contact (hopBack x)) i.val := by
  obtain ⟨_,_,_,z⟩ := p.complete.1
  obtain ⟨E₀,g⟩ := visible_resolution w.afterHubs
  have f := (w.scan_closed c.ranked c.schedule E₀ z).1
  have k := w.next.root.lit
  have t := (p.out.rebase_ok k).shows f g
  have l := (p.alignment h r).flag_eq a f.sealed g f.sparse t k
  exact l.trans (congrArg (fun b => oldAt b i.val) (p.out.publish_eq f g k))

theorem Scanned.read_eq (p : Scanned u s d₀ T t e j m l)
    (h : CoversBends s n src) (r : logFactor n ≤ B₀) (a : Reserve.occurs src k) :
    Reserve.Strand.read (disclose x s src B₀) k = cueAt s x k := by
  apply Reserve.Strand.agree
  intro b
  let i : Fin n := ⟨k,h.bound k a⟩
  obtain ⟨q,j,d,e,t⟩ := p.bent_slot (i:=i) b
  have u : Edge d₀.L i j := ⟨q,e,t⟩
  refine ⟨p.bit_eq h r (i:=i) ⟨j,.inl u⟩,?_⟩
  change Reserve.Strand.decideAt _ (s.1.1.1.2.2 k).1 = oldAt _ (s.1.1.1.2.2 k).1
  change (s.1.1.1.2.2 k).1 = j.val at d
  rw [d]
  exact p.bit_eq h r (i:=j) ⟨i,.inr u⟩

/-! The physical replay requests coincide with those characterized by the next active set. -/
def profile (c : w.ScanEnv) : Reserve.Strand.Shape :=
  (x.1.1.1.1.1.2,n,c.β,(litData (hopBack x).1.1).2.1)
def source (c : w.ScanEnv) (s : Pause F) : Reserve.Strand.Source F :=
  (c.profile,s.1.1.1,c.events,s.1.2.1)

theorem Scanned.route_eq (p : Scanned u s d₀ T t e j m l) (v : logFactor n ≤ c.β) :
    Reserve.Strand.route (c.source s) = Cue.route (issueAt n x s (c.selected s)) := by
  have h := Reserve.Strand.collect_eq (d:=c.selected s) n
    (disclose x s (c.selected s) c.β) (cueAt s x) (fun _ => p.read_eq p.covers v)
  change Reserve.Strand.send (c.source s) (Reserve.Strand.collect n
    (disclose x s (c.selected s) c.β) (c.selected s)) = _
  rw [h]
  rfl

end NR53.Front.Look.ScanEnv
