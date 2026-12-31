import NR53.OspreyDesk
import NR53.SkylarkIdle

/-! Each dirty key has a genuine group index and all names in the edit list are valid. -/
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
variable {a₁ a₂ : Filing} {g₁ g₂ : Log.Book} {d : Reserve.Shelf} {A : Finset (Fin n)}
variable {a₇ b₇ : PriceIndex} {k₁ : ℕ}

def updatePanel (a b : PriceIndex) (z : GroupPanel F) (d : Ids) : GroupPanel F :=
  (overWrite z.1 (portAt b) d,
   overWrite z.2 (statusAt F b) (stamps a.1.1 b.1.1 d).1)

theorem valid_stamp {f f' : Fin n → Fin n} (l : ListsAxes d A)
    (a : Filed f a₁) (b : Filed f' a₂)
    (t : Reserve.occurs (stamps a₁.1 a₂.1 d.1).1 k₁) : k₁ < n := by
  have q := (stamps_seen a₁.1 a₂.1 d.1 k₁).mp t
  rcases q with ((⟨j,r,rfl⟩|⟨j,r,rfl⟩)|r)
  · obtain ⟨i,_,rfl⟩ := (l.hit_iff _).mp r
    rw [a.key];exact (f i).isLt
  · obtain ⟨i,_,rfl⟩ := (l.hit_iff _).mp r
    rw [b.key];exact (f' i).isLt
  obtain ⟨i,_,rfl⟩ := (l.hit_iff _).mp r
  exact i.isLt

/-! Maintain the panel across a split or merge by updating the directory and the touched group records only. -/
section
variable {panel₀ : GroupPanel F}

include y in
theorem PanelFor.next (t : PanelFor w a₇ panel₀)
    (f : CountsFor w a₇) (g : CountsFor y b₇)
    (p : ListsAxes d A) (e : ∀ i ∉ A, w.guide.stage.pin i = y.guide.stage.pin i)
    (r : ∀ i ∉ A, w.guide.active i ↔ y.guide.active i) :
    PanelFor y b₇ (updatePanel a₇ b₇ panel₀ d.1) := by
  constructor
  · intro i
    simp only [updatePanel,overWrite_read]
    split
    · rfl
    next l =>
      rw [t.links,portAt,portAt,f.1.key,g.1.key,e i (mt (p.has i).mpr l)]
  · intro i
    simp only [updatePanel,overWrite_read]
    split
    · rfl
    next u =>
      have m := (untouched f.1 g.1 p e u).2
      have z : w.guide.stage.pin i = y.guide.stage.pin i := Fin.ext ((m i).mpr rfl)
      have l := t.active i
      dsimp only at l
      rw [z] at l
      rw [l,statusAt,statusAt,quiet_slope y f g p e r u]
  intro k l
  have q : ¬Reserve.occurs d.1 k := by
    intro a
    obtain ⟨i,_,rfl⟩ := (p.hit_iff _).mp a
    exact l.not_gt i.isLt
  have b : ¬Reserve.occurs (stamps a₇.1.1 b₇.1.1 d.1).1 k :=
    fun a => l.not_gt (valid_stamp p f.1 g.1 a)
  simpa only [updatePanel,overWrite_read,ite_eq_right q,ite_eq_right b] using t.outside k l

end

/-! A program for the complete panel update. The old and new group stamps are explicitly enumerated. -/
abbrev PanelJob (F : Type) := (PriceIndex × PriceIndex) × GroupPanel F × Ids

def stepPanel (v : PanelJob F) := updatePanel v.1.1 v.1.2 v.2.1 v.2.2

set_option maxHeartbeats 850000 in
theorem panel_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PanelJob F) (GroupPanel F)) (C : ℕ), ∀ v,
      (p.run v).1 = stepPanel v ∧ (p.run v).2 ≤ C*(v.2.2.1+1) := by
  let T := fun v : PanelJob F => ((3*v.2.2.1+1:ℕ):ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have l (v : PanelJob F) : (v.2.2.1:ℝ) ≤ T v := Nat.cast_le.mpr (by omega)
  have z := Paid.input (F:=F) (a:=id (α:=PanelJob F)) (T:=T)
  have a := paid_stamps z.fst.fst.fst.fst z.fst.snd.fst.fst z.snd.snd h l
  have r := Fixed.var (F:=F) (X:=PanelJob F × ℕ)
  have f := paid_overWrite (u:=fun v : PanelJob F => portAt v.1.2)
    z.snd.fst.fst z.snd.snd h (U:=fun _ => 1) (fun _ => le_rfl)
    (fun v => by rw [mul_one]; exact l v)
    ((fixed_portAt r.fst.fst.snd r.snd).paid _ (fun _ => le_rfl))
  have g := paid_overWrite (u:=fun v : PanelJob F => statusAt F v.1.2)
    z.snd.fst.snd a.fst h (U:=fun _ => 1) (fun _ => le_rfl)
    (fun v => by
      rw [mul_one]
      exact Nat.cast_le.mpr ((stamps_le v.1.1.1.1 v.1.2.1.1 v.2.2).trans (Nat.le_succ _)))
    ((fixed_statusAt r.fst.fst.snd r.snd).paid _ (fun _ => le_rfl))
  have out : Paid F (id (α:=PanelJob F)) stepPanel T := f.pair g
  obtain ⟨p,C,b⟩ := out
  refine ⟨p,C*3,fun v => ⟨(b v).1,?_⟩⟩
  have y : (p.run v).2 ≤ C*(3*v.2.2.1+1) := by
    exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*((3*v.2.2.1+1:ℕ):ℝ) from (b v).2)
  rw [Nat.mul_assoc]
  exact y.trans (Nat.mul_le_mul_left _ (by omega))

end NR53.Front.Look.ScanEnv
