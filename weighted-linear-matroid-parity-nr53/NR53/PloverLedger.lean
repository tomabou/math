import NR53.ShrikePeak
import NR53.IbisUpdate
import NR53.PloverProgram

/-! Soundness of the omitted groups, including groups about to receive a relabeled axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j m : ℕ}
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
variable (p : Scanned h.beginAt s d₀ T t e j m l)
  (hx : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β)
  (lim : roots.1 ≤ w.openingRoots.card)
  (file : Filed w.guide.stage.pin a₁)
  (file' : Filed y.guide.stage.pin a₂)
  (ed : ListsAxes f₀ (allEdits w y (c.changesAt s roots)))

section

def keyRequest (c : w.ScanEnv) (s : Pause F) (a b : Filing) (d : Reserve.Shelf) :
    KeyRequest F := (((a.1,b.1),d.1,recordedKeys s),c.drawer s)

include file file' ed in
theorem not_touched (a : ¬Reserve.occurs (touched (c.keyRequest s a₁ a₂ f₀)).1 k) :
    QuietGroup w y c s roots k := by
  have q : ¬hit (union3 (stamps a₁.1 a₂.1 f₀.1).1
      (keyList a₂.1 (serial (extentOf (c.drawer s)))) (recordedKeys s)) k := a
  rw [union3_hit,keyList_seen] at q
  obtain ⟨f,b⟩ := untouched file file' ed (fun _ v => edit_pins y v)
    (fun u => q (.inl (.inl u)))
  refine ⟨f,b,?_,fun u => q (.inr u)⟩
  intro i e
  exact le_of_not_gt (fun v => q (.inl (.inr
    ⟨_,(serial_occurs ..).mpr v,(file'.key i).trans e⟩)))

def nextTags (c : w.ScanEnv) (s : Pause F) (roots : Ids) (a : TagTable) :=
  shiftTags n a s c.tree (c.changesAt s roots).1

include p hx r lim in
theorem Scanned.kept_handle (g : QuietGroup w y c s roots (y.guide.stage.pin i).val)
    (a : Tagged w a₀) (u : Aligned w a₀ c.old c.pins entries)
    (b : y.savedAt (c.slim s) i) :
    c.pins (y.guide.stage.pin i).val = i.val ∧
    entries (y.guide.stage.pin i).val = (c.nextTags s roots a₀).2.1 (c.slim s i.val) := by
  obtain ⟨d,q,t⟩ := p.quiet_peak y hx r g b
  have e := (g.same i).mpr rfl
  have v := (p.quiet_velocity y r g e).trans b.1
  have z : c.old i.val ≠ 0 := by
    rcases q with x|⟨j,_,_,x⟩ <;> omega
  have h₀ := u i ⟨v,z⟩ ((congrArg c.pins e).trans d)
  rw [e] at h₀
  refine ⟨d,?_⟩
  rw [t]
  exact h₀.trans ((p.redirect y r h.list lim).preserved a q).symm

end

/-! Rebuild both physical tables only at listed keys, obtaining the precondition of the following scan. -/
section

def nextPatch (c : w.ScanEnv) (s : Pause F) (roots : Ids) (a : TagTable)
    (z : Mem ℕ) (b b' : Filing) (d : Reserve.Shelf) : ParentPatch F :=
  (c.keyRequest s b b' d,c.bestList s,c.nextTags s roots a,c.pins,z)

include p hx r lim file file' ed

theorem Scanned.patch_holds (a : Tagged w a₀) (u : Aligned w a₀ c.old c.pins entries) :
    let z := patchParents (c.nextPatch s roots a₀ entries a₁ a₂ f₀)
    HoldsPeak y (c.nextTags s roots a₀) (c.slim s) (c.selectedPins s) z.1 z.2 := by
  intro z i d e
  let k := (y.guide.stage.pin i).val
  let q := (touched (c.keyRequest s a₁ a₂ f₀)).1
  change overWrite c.pins (c.selectedPins s) q k = i.val ∧
    overWrite entries (fun j => (c.nextTags s roots a₀).2.1 (c.slim s (c.selectedPins s j)))
      q k = (c.nextTags s roots a₀).2.1 (c.slim s i.val)
  rw [overWrite_read,overWrite_read]
  by_cases f : Reserve.occurs q k
  · rw [ite_eq_left f,ite_eq_left f,show c.selectedPins s k = i.val from e]
    exact ⟨rfl,rfl⟩
  rw [ite_eq_right f,ite_eq_right f]
  exact p.kept_handle y hx r lim (not_touched y file file' ed f) a u d

theorem Scanned.patched (a : Tagged w a₀) (u : Aligned w a₀ c.old c.pins entries) :
    let z := patchParents (c.nextPatch s roots a₀ entries a₁ a₂ f₀)
    StoredPeaks y (w.nextOrder y d₀) c.base (c.nextTags s roots a₀) z.2 a₂.1 z.1 := by
  obtain ⟨m,q⟩ := p.slim_spec y hx r rfl
  obtain ⟨m',q'⟩ := transfer_priorities y m q
  exact stored_peaks (p.ranking y).2.1 m' q' (p.tagged y r h.list lim a)
    (p.patch_holds y hx r lim file file' ed a u) file'.key

end

/-! Every edited axis pays for three key insertions at the full access rate. -/
section
open Phys.Uncut Phys.Reader.Collect

section
variable {ζ : Pocket F}

include p r lim ed in
theorem Scanned.edits_at_rate :
    f₀.1.1*c.speed ≤ (areaCost w+y.relabeled.card)*c.speed + c.surcharge roots := by
  have f := front_axes (n:=n) (simple_changes c s roots) (fun _ e => p.front_bound y r h.list lim e)
  have z := p.front_charge y r roots
  rw [f.length] at z
  have t : f₀.1.1 ≤ areaCost w+y.relabeled.card + ((frontAxes n (c.changesAt s roots)).card+1) := by
    rw [ed.length,allEdits]
    have u := card_union_le (splitting w) y.relabeled
    have l := card_union_le (splitting w ∪ y.relabeled) (frontAxes n (c.changesAt s roots))
    unfold areaCost
    omega
  exact (Nat.mul_le_mul_right _ t).trans (by rw [Nat.add_mul]; exact Nat.add_le_add_left z _)

def editReserve (w : Look R x P) (S : ℕ) := axisReserve w*S + w.dueSum*S

include p r lim ed in
theorem Scanned.edits_credit (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F) :
    f₀.1.1*c.speed + editReserve y c.speed ≤ editReserve w c.speed + c.changes := by
  have a := p.edits_at_rate y r lim ed
  have b := Nat.mul_le_mul_right c.speed (drop_reserve y v o f)
  have d := surcharge_plus (c:=c) y lim
  unfold editReserve
  rw [Nat.add_mul] at b
  omega

def patchCredit (w : Look R x P) (β S : ℕ) (ρ : Fin n → ℕ) :=
  parentCredit w β S ρ + 3*editReserve w S

include p hx r lim ed in
theorem Scanned.patch_credit (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F)
    (a a' : Filing) :
    patchWork (c.keyRequest s a a' f₀) + patchCredit y c.β c.speed (w.nextOrder y d₀) ≤
      patchCredit w c.β c.speed c.ρ + 5*c.changes := by
  have q := p.edits_credit y r lim ed v o f
  have u := p.recorded_fee y
  have z := p.tab_cost y hx r
  have d := Nat.mul_le_mul_left (3*f₀.1.1 + (recordedKeys s).1) p.query_limit
  rw [Nat.add_mul _ _ c.speed,Nat.mul_assoc _ _ c.speed] at d
  unfold patchCredit
  change tabWork (c.surface s) (c.poolAt s) +
    (3*f₀.1.1+(recordedKeys s).1)*queryRate (c.surface s) + _ ≤ _
  omega

end

/-! A memory job has an amortized bound independent of the number of unmodified axes. -/
section
variable {ζ : Pocket F} {C' K' : ℕ}

def memoryJob (c : w.ScanEnv) (s : Pause F) (roots : Ids) (a : TagTable)
    (z : Mem ℕ) (b b' : Filing) (d : Reserve.Shelf) : MemoryJob F :=
  (((n,a),s,c.tree,(c.changesAt s roots).1),c.keyRequest s b b' d,c.bestList s,c.pins,z)

def memoryReserve (w : Look R x P) (β S C K : ℕ) (ρ : Fin n → ℕ) :=
  C*(w.dueSum*S) + K*patchCredit w β S ρ

include p hx r lim ed in
theorem Scanned.memory_cost (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F)
    (a : TagTable) (a' a'' : Filing)
    (u : τ ≤ C * tagWork ((n,a),s,c.tree,(c.changesAt s roots).1) +
      K * patchWork (c.keyRequest s a' a'' f₀)) :
    τ + memoryReserve y c.β c.speed C K (w.nextOrder y d₀) ≤
      memoryReserve w c.β c.speed C K c.ρ + (C+5*K)*c.changes := by
  have q := Nat.mul_le_mul_left K (p.patch_credit y hx r lim ed v o f a' a'')
  have t := Nat.mul_le_mul_left C (surcharge_plus (c:=c) y lim)
  have g := Nat.mul_le_mul_left C (p.tag_time y r roots a)
  unfold memoryReserve
  linarith only [q,t,g,u]

include p hx r lim file file' ed in
theorem Scanned.memory_step (v : Denotes x n ζ) (o : Ordered n x) (f : Held.Frame F)
    (a : Tagged w a₀) (u : Aligned w a₀ c.old c.pins entries)
    {prog : Code F (MemoryJob F) SavedState}
    (e : ∀ z, (prog.run z).1 = updateMemory z ∧
      (prog.run z).2 ≤ C*tagWork z.1 + K*patchWork z.2.1) :
    let z := prog.run (c.memoryJob s roots a₀ entries a₁ a₂ f₀)
    StoredPeaks y (w.nextOrder y d₀) c.base z.1.1 z.1.2.2 a₂.1 z.1.2.1 ∧
      z.2 + memoryReserve y c.β c.speed C K (w.nextOrder y d₀) ≤
      memoryReserve w c.β c.speed C K c.ρ + (C+5*K)*c.changes := by
  obtain ⟨z,b⟩ := e (c.memoryJob s roots a₀ entries a₁ a₂ f₀)
  dsimp only
  rw [z]
  exact ⟨p.patched y hx r lim file file' ed a u,
    p.memory_cost y hx r lim ed v o f a₀ a₁ a₂ b⟩

end

end

end NR53.Front.Look.ScanEnv
