import NR53.TealRelay

/-! The reverse entry encodes an old handle. The forward entry at its new owner is the very same handle. -/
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

theorem Redirect.forward (r : Redirect w s g₉ src) (a : TagTable)
    (v : w.guide.active i) :
    (shiftTags n a s g₉ src).2.1 (successorCode s (i.val+2)) = a.2.1 (i.val+2) := by
  have u (k : ℕ) (q : Reserve.occurs src k)
      (e : (oldTag true a s g₉ k).1 = successorCode s (i.val+2)) : k = i.val := by
    rcases r.from_axis a true q with z|⟨j,f,b,z⟩
    · obtain ⟨j,l⟩ := r.image i v
      rw [z,l] at e
      change 0 = j.val+2 at e
      omega
    rw [z] at e
    exact f.symm.trans (congrArg Fin.val (r.distinct _ _ b v e))
  change scatterSlot (freshTags a src).1 (oldTag true a s g₉) src _ = _
  by_cases b : Reserve.occurs src i.val
  · have e := r.eq_at a true v
    rw [scatter_hit _ b
      (show (oldTag true a s g₉ i.val).1 = successorCode s (i.val+2) from congrArg Prod.fst e) u,e]
    rfl
  rw [scatter_away _ (fun k q e => b ((u k q e) ▸ q)),r.outside i v b,fresh_keep _ b]

theorem Redirect.preserved (r : Redirect w s g₉ src) (a : Tagged w a₀)
    {N : ℕ} (v : w.PriorName ν N k) :
    (shiftTags n a₀ s g₉ src).2.1 (successorCode s k) = a₀.2.1 k := by
  rcases v with rfl|⟨i,b,_,rfl⟩
  · rw [a.one.1]
    exact (r.tiny a (show 1 < 2 by decide)).1
  exact r.forward a₀ b

theorem Tagged.decode (a : Tagged w a₀) {N : ℕ} (f : w.ParentCode ν N i k) :
    a₀.2.2 (a₀.2.1 k) = k := by
  rcases parent_name f with rfl|⟨j,b,rfl⟩
  · rw [a.one.1,a.one.2]
  exact a.read j b

/-! The representation invariant concerns only a selected passive axis. Its handle is canonical. -/
def linkedMemo (a : TagTable) (tags labels pins : Mem ℕ) : MemoRef :=
  (true,tags,a.2.2,labels,pins)

def Aligned (w : Look R x P) (a : TagTable) (source pins tags : Mem ℕ) :=
  ∀ i : Fin n, w.savedAt source i → pins (w.guide.stage.pin i).val = i.val →
    tags (w.guide.stage.pin i).val = a.2.1 (source i.val)

def HoldsPeak (w : Look R x P) (a : TagTable) (source pins fresh tags : Mem ℕ) :=
  ∀ i : Fin n, w.savedAt source i → pins (w.guide.stage.pin i).val = i.val →
    fresh (w.guide.stage.pin i).val = i.val ∧
      tags (w.guide.stage.pin i).val = a.2.1 (source i.val)

structure StoredPeaks (w : Look R x P) (ν : Fin n → ℕ) (base : Mem ℕ)
    (a : TagTable) (tags labels pins : Mem ℕ) : Prop where
  table : Tagged w a
  memo : w.Memorized ν base (oldRead (linkedMemo a tags labels pins))
  peak : w.PeakPins base (oldRead (linkedMemo a tags labels pins)) pins
  aligned : Aligned w a (oldRead (linkedMemo a tags labels pins)) pins tags

theorem stored_in_group (h : Ranked w.guide ν) (p : w.Memorized ν S₀ S₂)
    (q : w.PeakPins S₀ S₂ ps) (v₀ : w.guide.velocity i = 1) :
    ∃ j, w.guide.stage.pin j = w.guide.stage.pin i ∧ ps (w.guide.stage.pin i).val = j.val ∧
      w.savedAt S₂ j := by
  obtain ⟨l,f⟩ := passive_start (w:=w) v₀ ν
  obtain ⟨j,b,u,g⟩ := group_peak h p q f.active
  have e := congrArg Subtype.val (w.same_cluster.mpr f.same)
  rw [show w.guide.stage.pin l = w.guide.stage.pin i from e] at u
  exact ⟨j,(congrArg Subtype.val b).trans e,u,g⟩

theorem linked_at (h : Ranked w.guide ν) (p : w.Memorized ν S₀ S₂)
    (q : w.PeakPins S₀ S₂ ps) (a : Tagged w a₀)
    (g : HoldsPeak w a₀ S₂ ps ps' entries)
    (b : ∀ i : Fin n, labels i.val = (w.guide.stage.pin i).val)
    (v₀ : w.guide.velocity i = 1) :
    ps' (w.guide.stage.pin i).val = ps (w.guide.stage.pin i).val ∧
      oldRead (linkedMemo a₀ entries labels ps') i.val = clipped w S₂ ps' i := by
  obtain ⟨j,e,u,d⟩ := stored_in_group h p q v₀
  obtain ⟨z,t⟩ := g j d (by rw [e,u])
  rw [e] at z t
  have r : ps' (w.guide.stage.pin i).val = ps (w.guide.stage.pin i).val := z.trans u.symm
  refine ⟨r,?_⟩
  change (if ps' (labels i.val) = i.val then a₀.2.2 (entries (labels i.val)) else 0) = _
  rw [b,clipped,z]
  split
  next eq =>
    obtain rfl := Fin.ext eq
    obtain ⟨k,f⟩ := passive_start (w:=w) d.1 ν
    rw [t]
    exact a.decode (saved_parent p d f)
  rfl

/-! A canonical handle at each selected axis is sufficient for the full memo and maximality specifications. -/
theorem stored_peaks (h : Ranked w.guide ν) (p : w.Memorized ν S₀ S₂)
    (q : w.PeakPins S₀ S₂ ps) (a : Tagged w a₀)
    (g : HoldsPeak w a₀ S₂ ps ps' entries)
    (b : ∀ i : Fin n, labels i.val = (w.guide.stage.pin i).val) :
    StoredPeaks w ν S₀ a₀ entries labels ps' := by
  have r := fun i (z : w.guide.velocity i = 1) => linked_at h p q a g b z
  have t : w.PeakPins S₀ S₂ ps' := by
    intro i u
    obtain ⟨j,e,d,x,c⟩ := q i u
    exact ⟨j,e,d,(r i u.1).1.trans x,c⟩
  obtain ⟨u,v⟩ := peaks_only p t (fun i z => (r i z).2)
  refine ⟨a,u,v,?_⟩
  intro i z x
  have e := r i z.1
  have m := e.2
  rw [clipped,ite_eq_left x] at m
  rw [m]
  exact (g i ⟨z.1,fun u => z.2 (m.trans u)⟩ (e.1.symm.trans x)).2

def seedHandles (n : ℕ) (source pins : Mem ℕ) :=
  tab 0 n (fun k => source (pins k))

theorem seed_peaks (h : Ranked w.guide ν) (p : w.Memorized ν S₀ S₂)
    (q : w.PeakPins S₀ S₂ ps) (b : ∀ i : Fin n, labels i.val = (w.guide.stage.pin i).val) :
    StoredPeaks w ν S₀ (firstTags n) (seedHandles n S₂ ps) labels ps := by
  refine stored_peaks h p q (first_tagged w) ?_ b
  intro i d e
  obtain ⟨j,f⟩ := passive_start (w:=w) d.1 ν
  have z : S₂ i.val < n+2 := by
    rcases parent_name (saved_parent p d f) with v|⟨k,_,v⟩ <;> omega
  refine ⟨e,?_⟩
  rw [seedHandles,tab_in _ _ (w.guide.stage.pin i).isLt,e]
  exact (tab_in 0 id z).symm

end NR53.Front.Look.ScanEnv
