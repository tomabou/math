import NR53.FrostOpened
import NR53.FrostPull
import NR53.FrostBudget

/-! Exact child-group and address list from the old directory, selected roots and saved headers. -/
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

def openPacket (a : Filing) (raw : Mem (Pile F)) (top : Mem ℕ) (lit : Reserve.Index)
    (roots : Ids) : PullIn F := (a,raw,top,lit,roots)

theorem open_fee (a : Filed w.guide.stage.pin a₃)
    (o : w.Conforms baseKey) (u : w.Outline baseKey top lit)
    (r : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (raw : Mem (Pile F)) :
    visitsCost (openPacket a₃ raw top lit roots) ≤
      (splitting w).card + (receding w).card + 3*w.openingRoots.card + 1 := by
  change listCost (inspectAt a₃.2.1 top lit roots) roots + roots.1 + 1 ≤ _
  rw [visit_fee a.folders u r b]
  have g := visit_size o u
  omega

theorem release_spec (a : Filed w.guide.stage.pin a₃)
    (o : w.Conforms baseKey) (u : w.Outline baseKey top lit)
    (r : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (h : HeaderReads w raw) :
    let z := releaseFiles (openPacket a₃ raw top lit roots)
    Filed w.childHub z.1 ∧ ListsAxes z.2 (splitting w) :=
  a.pulled o u h (read_visits a.folders u r b)

/-! Labels outside the working interval stay zero. This permits exact substitution of the resulting array into the numerical scan. -/
section
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}

structure LiveGroups (f : Fin n → Fin n) (a : Filing) : Prop extends Filed f a where
  outside : ∀ i, n ≤ i → a.1 i = 0

theorem LiveGroups.change (l : LiveGroups f a₃) (z : ListsAxes d A)
    (g : Filed f₁ (refile a₃ f₂ d.1)) : LiveGroups f₁ (refile a₃ f₂ d.1) := by
  refine ⟨g,fun i h => ?_⟩
  have q : ¬ Reserve.occurs d.1 i := by
    intro b
    obtain ⟨j,_,rfl⟩ := (z.hit_iff i).mp b
    exact Nat.not_le.mpr j.isLt h
  change overWrite a₃.1 f₂ d.1 i = 0
  rw [overWrite_read,ite_eq_right q,l.outside i h]

theorem LiveGroups.identity (a : LiveGroups w.childHub a₃) :
    a₃.1 = (litData (hopBack x).1.1).2.1 := by
  funext i
  by_cases h : i < n
  · let j : Fin n := ⟨i,h⟩
    exact (a.key j).trans (w.next.root.lit.hub j).symm
  rw [a.outside _ (le_of_not_gt h)]
  change 0 = tab 0 (climb x).1.1.1.1.1.1
    (fromPin (climb x).1.1.1.1 (climb x).2) i
  exact (tab_out _ _ (show (climb x).1.1.1.1.1.1 ≤ i from
    w.mid.data.length.le.trans (le_of_not_gt h))).symm

/-! Full label domains are preserved by release and regroup. -/
section

theorem LiveGroups.split (a : LiveGroups w.guide.stage.pin a₃)
    (o : w.Conforms baseKey) (u : w.Outline baseKey top lit)
    (r : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card)
    (t : HeaderReads w raw) :
    let z := releaseFiles (openPacket a₃ raw top lit roots)
    LiveGroups w.childHub z.1 ∧ ListsAxes z.2 (splitting w) := by
  have e := release_spec a.toFiled o u r b t
  exact ⟨a.change (f₂:=Reserve.Strand.pointers raw) (read_visits a.folders u r b) e.1,e.2⟩

include y in
theorem LiveGroups.combine (a : LiveGroups w.childHub a₃) (z : RoutesFor w y b₃ tables) :
    let u := regroup a₃ tables
    LiveGroups y.guide.stage.pin u.1 ∧ ListsAxes u.2 y.relabeled := by
  have b := z.relabels y a.folders
  exact ⟨a.change (f₂:=Reserve.Strand.host a₃.1 tables) b (a.toFiled.merge y z b),b⟩

end

/-! An alternative to the representative is always available in the first two slots of a group. -/
section
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}

def alternative (a : Filing) (k : ℕ) :=
  let d := (a.2.1 k).1.2
  if d 0 = k then d 1 else d 0

theorem has_tip (w : Look R x P) (i : Fin n) :
    ∃ j, w.guide.stage.pin j = w.guide.stage.pin i ∧ w.guide.stage.pin i ≠ j := by
  obtain ⟨t,h⟩ := w.parts.exists_tip (w.parts.ofAxis i)
  refine ⟨w.parts.tip t,congrArg Subtype.val h,?_⟩
  have d := (w.parts.diff t).symm
  rw [h] at d
  exact d

theorem Filed.alternate (a : Filed w.guide.stage.pin a₃) (i : Fin n) :
    ∃ j : Fin n, alternative a₃ (w.guide.stage.pin i).val = j.val ∧
      w.guide.stage.pin j = w.guide.stage.pin i ∧ w.guide.stage.pin i ≠ j := by
  let k := w.guide.stage.pin i
  obtain ⟨j,g,t⟩ := has_tip w i
  have m := a.folders k.val
  obtain ⟨p,l,z⟩ := (m.2 _).mpr ⟨k,rfl,congrArg Fin.val (w.guide.stage.fixed i)⟩
  obtain ⟨q,r,v⟩ := (m.2 _).mpr ⟨j,rfl,congrArg Fin.val g⟩
  have e : p ≠ q := by
    rintro rfl
    exact t (Fin.ext (z.symm.trans v))
  have b : 1 < (a₃.2.1 k.val).1.1 := by omega
  have u : 0 < (a₃.2.1 k.val).1.1 := by omega
  have H : hit (a₃.2.1 k.val) (alternative a₃ k.val) ∧ alternative a₃ k.val ≠ k.val := by
    unfold alternative
    dsimp only
    split
    next h =>
      exact ⟨⟨1,b,rfl⟩,fun v => Nat.zero_ne_one (m.1.1 _ u _ b (h.trans v.symm))⟩
    next h => exact ⟨⟨0,u,rfl⟩,h⟩
  obtain ⟨y,f,l⟩ := (m.2 _).mp H.1
  exact ⟨y,f.symm,Fin.ext l,fun e => H.2 (f.symm.trans (congrArg Fin.val e.symm))⟩

/-! Reading activity at two positions distinguishes all three types of group. -/
theorem leader_status (w : Look R x P) (i : Fin n) :
    w.guide.active (w.guide.stage.pin i) ↔ w.guide.stage.level i = 1 := by
  rw [← w.guide.falls,w.guide.speed,w.guide.stage.fixed,w.guide.stage.common]
  have := w.guide.stage.max i
  split_ifs <;> grind

theorem other_status (w : Look R x P) (i j : Fin n)
    (a : w.guide.stage.pin j = w.guide.stage.pin i) (b : w.guide.stage.pin i ≠ j) :
    w.guide.active j ↔ w.guide.stage.level i = 2 := by
  have l : w.guide.stage.level j = w.guide.stage.level i := by
    rw [← w.guide.stage.common j,a,w.guide.stage.common]
  rw [← w.guide.falls,w.guide.speed,l,a,ite_eq_right b]
  split_ifs <;> grind

theorem same_passive (w : Look R x P) (i j : Fin n)
    (e : w.guide.stage.pin j = w.guide.stage.pin i) :
    w.guide.velocity j = 1 ↔
      if w.guide.stage.level i = 1 then j ≠ w.guide.stage.pin i
      else w.guide.stage.level i = 2 ∧ j = w.guide.stage.pin i := by
  have l : w.guide.stage.level j = w.guide.stage.level i := by
    rw [← w.guide.stage.common j,e,w.guide.stage.common]
  rw [w.guide.speed,l,e]
  have := w.guide.stage.max i
  split_ifs <;> grind

end

end

end NR53.Front.Look.ScanEnv
