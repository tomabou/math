import NR53.AxleFull
import NR53.BundleInitPacket

/-! Expose the reusable query structure by tuple projection. All large arrays are retained from the preceding computation. -/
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

abbrev Print (F : Type) := Pause F × Log.Book × Reserve.Strand.Payload F

def viewer : Code F (Packet F × Print F) (Reserve.Strand.Surface F) :=
  .pair (.seq .snd (.seq .snd (.seq .snd .fst))) (.pair (.pair (.seq .fst (.seq .fst (.seq .fst .fst))) (.seq .snd (.seq .fst (.seq .fst .fst))))
    (.pair (.seq .fst (.seq .fst (.seq .snd (.seq .fst .fst)))) (.seq .fst (.seq .fst (.seq .snd (.seq .fst .snd))))))

theorem viewer_result {z : Print F}
    (h : z.2.2 = Reserve.Strand.payload (c.source z.1)) :
    viewer.run (c.pack tips roots,z) = (c.surface z.1,0) := by
  rcases z with ⟨s,g,q⟩
  change q = Reserve.Strand.payload (c.source s) at h
  subst q
  rfl

def recordScan (p : Code F (Packet F) (Print F)) :=
  (Code.id.pair p).seq (Code.snd.pair viewer)

theorem record_result {p : Code F (Packet F) (Print F)}
    (h : (p.run (c.pack tips roots)).1.2.2 =
      Reserve.Strand.payload (c.source (p.run (c.pack tips roots)).1.1)) :
    (recordScan p).run (c.pack tips roots) =
      (((p.run (c.pack tips roots)).1,c.surface (p.run (c.pack tips roots)).1.1),
        (p.run (c.pack tips roots)).2) := by
  simp only [recordScan,Code.run,viewer_result h,zero_add,add_zero]

/-! Recover the time as well as the handle of the first effective reference. Injectivity is needed only on written axes. -/
section

def poolAt (c : w.ScanEnv) (s : Pause F) := (Reserve.Strand.payload (c.source s)).2

theorem Scanned.pool_eq (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β) :
    c.poolAt s = cues n s x (c.selected s) :=
  Reserve.Strand.collect_eq (d:=c.selected s) n
    (disclose x s (c.selected s) c.β) (cueAt s x) (fun _ => p.read_eq p.covers r)

include y in
theorem Scanned.first_time (p : Scanned u s d₀ T t e j m l) (r : logFactor n ≤ c.β)
    (a : i ∈ extrasOf y d₀) :
    (c.poolAt s).2.2.1 i.val = y.guide.startRank d₀.L d₀.order i := by
  rw [p.pool_eq r]
  have h := p.covers
  obtain ⟨l,r,g⟩ := (p.granted y h).mpr ((coord i).mpr a)
  let v : Fin n := ⟨l,h.bound l r⟩
  obtain ⟨⟨q,b,k,t⟩,_⟩ := Cue.best r g (p.bound_early y (i:=v) g)
  let j' : Fin n := ⟨q,h.bound q b⟩
  obtain ⟨j,u,f,_⟩ := p.lower_early y (i:=j') k
  have w₁ : Cue.choice (cues n s x (c.selected s)) i.val = anchorOf s d₀ j := t.trans f
  obtain ⟨k',e,z,m⟩ := p.positioned y h i a
  have a₁ : j = k' := p.settledFile.inj u e ((congrArg Prod.snd w₁).symm.trans z)
  subst k'
  exact (congrArg Prod.fst w₁).trans m

end

end NR53.Front.Look.ScanEnv
