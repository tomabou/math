import NR53.BundleScanTheorem
import NR53.BundleInitPacket
import NR53.BundleKeyLists
import NR53.LaneCost

/-! Allow a single common constant across setup and the scan. Charge the physical root list only at expiry. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot

section
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {tips : Mem ℕ} {roots : Ids}

def wallet (w : Look R x P) (β : ℕ) (ρ : Fin n → ℕ) := fund w β ρ + w.dueSum
def fullBudget (β d R : ℕ) := unitBudget β d R + d + 1

theorem fee_sum {C D q t a b s j : ℕ} (pos : 0 < C)
    (setup : q ≤ D * (j*s)) (scan : t+C*a ≤ C*b) :
    q+t+(C+D)*a ≤ (C+D)*(b+j*s) := by
  have v : a ≤ b := Nat.le_of_mul_le_mul_left ((Nat.le_add_left _ _).trans scan) pos
  have u := Nat.mul_le_mul_left D v
  rw [Nat.add_mul,Nat.mul_add (C+D),Nat.add_mul C D b,Nat.add_mul C D (j*s)]
  omega

theorem wallet_time {C D q t a b : ℕ} (pos : 0 < C)
    (setup : q ≤ D * ((a+c.events.1+1)*(c.J+2))) (le : a ≤ w.openingRoots.card)
    (y : Look w.peel.hubs (hopBack x) w.peel.parts) (ρ : Fin n → ℕ)
    (scan : t+C*(b+fund y c.β ρ*c.speed) ≤
      C*((fund w c.β c.ρ+unitBudget c.β c.events.1 (ratePairs n x))*c.speed+
        prepay c.height c.allocated)) :
    q+t+(C+D)*(b+wallet y c.β ρ*c.speed) ≤
      (C+D)*((wallet w c.β c.ρ+fullBudget c.β c.events.1 (ratePairs n x))*c.speed+
        prepay c.height c.allocated) := by
  have u := setup.trans (Nat.mul_le_mul_left D (Nat.mul_le_mul_left _
    (show c.J+2 ≤ c.speed from Nat.le_add_left _ _)))
  have p := fee_sum pos u scan
  have d := w.pay_roots y
  have h : a+c.events.1+1+y.dueSum ≤ w.dueSum+c.events.1+1 := by omega
  have v := Nat.mul_le_mul_left (C+D) (Nat.mul_le_mul_right c.speed h)
  unfold wallet fullBudget
  refine le_trans (b := q+t+(C+D)*(b+fund y c.β ρ*c.speed)+(C+D)*(y.dueSum*c.speed)) ?_ ?_
  · exact le_of_eq (by ring)
  have k := (Nat.add_le_add_right p ((C+D)*(y.dueSum*c.speed)))
  rw [Nat.mul_add (C+D) _ ((a+c.events.1+1)*c.speed),
    add_assoc _ ((C+D)*((a+c.events.1+1)*c.speed)),← Nat.mul_add (C+D) ((a+c.events.1+1)*c.speed),
    ← Nat.add_mul (a+c.events.1+1) y.dueSum] at k
  exact (k.trans (Nat.add_le_add_left v _)).trans_eq (by ring)

/-! A uniform program constructs the initial rank walker with exact setup time bounded by the number of roots and posted pairs times tree height. -/
def setupCost (b : Packet F) := Log.startCost (seedMarks b)

theorem paid_seedWalker (F : Type) [Field F] [DecidableEq F] :
    Paid F id (seedWalker (F:=F)) (fun b => (setupCost b:ℝ)) := by
  have h : Budget (fun b : Packet F => (setupCost b:ℝ)) :=
    Log.paint_budget (fun b : Packet F => (seedMarks b).1)
      (fun b => (seedMarks b).2.1.1+(seedMarks b).2.2.1)
  have l := Fixed.var (F:=F) (X:=Packet F)
  have d := (fixed_seedMarks.paid id h).seq ((Log.paid_firstMarks F).pull (seedMarks (F:=F)))
  have a := (fixed_seedTable.paid id h).pair d
  have p := (Fixed.num 0).pair (Fixed.num 0) (F:=F) (X:=Packet F)
  exact (l.fst.paid id h).pair
    (((a.pair (fixed_emptySides.paid id h)).pair (p.paid id h)).pair ((Fixed.num 0).paid id h))

theorem launch (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (Walker F)) (C : ℕ),
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids} (h : Opening c tips roots),
      let z := p.run (c.pack tips roots)
      z.1 = h.beginAt.walk 0 ∧ z.2 ≤ C*((roots.1+c.events.1+1)*(c.J+2)) := by
  obtain ⟨p,C,h⟩ := paid_seedWalker F
  refine ⟨p,C,?_⟩
  intro n U H _ D R x P w c tips roots e
  have a := h (c.pack tips roots)
  refine ⟨a.1.trans e.packet,?_⟩
  change (p.run (c.pack tips roots)).2 ≤ C*setupCost (c.pack tips roots)
  exact_mod_cast (show ((p.run (c.pack tips roots)).2:ℝ) ≤
    (C:ℝ)*(setupCost (c.pack tips roots):ℝ) from a.2)

/-! Setup and the full sparse scan on public inputs, with a single costed execution. -/
theorem sparse_scan (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Packet F) (Pause F)) (C : ℕ), 0 < C ∧
    ∀ {n : ℕ} {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
      {x : Cabinet F} {P : H → FamilyOut F (Fin n)} {w : Look R x P}
      {c : w.ScanEnv} {tips : Mem ℕ} {roots : Ids}
      (h : Opening c tips roots), roots.1 ≤ w.openingRoots.card →
      let z := p.run (c.pack tips roots)
      ∃ v T t e j m l, Scanned h.beginAt z.1 v T t e j m l ∧
        ∀ y : Look w.peel.hubs (hopBack x) w.peel.parts,
          z.2+C*(prepay c.height T+wallet y c.β (w.nextOrder y v)*c.speed) ≤
            C*((wallet w c.β c.ρ+fullBudget c.β c.events.1 (ratePairs n x))*c.speed+
              prepay c.height c.allocated) := by
  obtain ⟨p,K,r⟩ := launch F
  obtain ⟨q,C,pos,a⟩ := full_scan F
  refine ⟨p.seq q,C+K,by omega,?_⟩
  intro n U H _ D R x P w c tips roots h compact
  obtain ⟨eq,start⟩ := r h
  obtain ⟨v,T,t,e,j,m,l,run,time⟩ := a h.beginAt rfl rfl
  dsimp only [Code.run]
  rw [eq]
  exact ⟨v,T,t,e,j,m,l,run,fun y =>
    wallet_time pos start compact y (w.nextOrder y v) (time y)⟩

end

/-! Fields used to build the group metadata. Only array probes of the chart and order are needed. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {base old ranks : Mem ℕ}
  {i j : Fin n} {k l β : ℕ}
open Reserve.ByKey

abbrev Fields (F : Type) := (Reserve.Config F × Front.Data F) × Mem ℕ × Mem ℕ × Mem ℕ

def fields (x : Cabinet F) (n β : ℕ) (base old ranks : Mem ℕ) : Fields F :=
  ((setup x n β,litData (hopBack x).1.1),base,old,ranks)

def sizeOfData (b : Fields F) := b.1.1.2.2.1
def parentKey (b : Fields F) := stageKey b.1.1
def childKey (b : Fields F) := b.1.2.2.1
def passive (b : Fields F) (i : ℕ) := decide (rateAt b.1.1.1 i = 1)
def moving (b : Fields F) := Reserve.oldAt b.1.1.1
def side (b : Fields F) (i : ℕ) := decide (i < b.1.1.2.1)
def savedFlag (b : Fields F) (i : ℕ) := passive b i && !decide (b.2.2.1 i = 0)
def weightOf (b : Fields F) := b.2.1
def earlier (b : Fields F) (i : ℕ) := sizeOfData b - b.2.2.2 i
def tags (b : Fields F) := lightFlags b.1.1 b.1.2

theorem parent_eq (w : Look R x P) (i : Fin n) :
    parentKey (fields x n β base old ranks) i.val = (w.guide.stage.pin i).val := w.lane_head i β

theorem child_eq (w : Look R x P) (i : Fin n) :
    childKey (fields x n β base old ranks) i.val = (w.childHub i).val := w.lane_child i

theorem passive_eq (w : Look R x P) (i : Fin n) :
    passive (fields x n β base old ranks) i.val = true ↔ w.guide.velocity i = 1 := by
  change decide (rateAt (contact x) i.val = 1) = true ↔ _
  rw [decide_eq_true_eq,w.view.speed]

theorem side_eq (w : Look R x P) (i : Fin n) :
    side (fields x n β base old ranks) i.val = w.dye i :=
  Bool.eq_iff_iff.mpr (by rw [side,decide_eq_true_eq,w.side_of_row];rfl)

theorem saved_eq (w : Look R x P) (i : Fin n) :
    savedFlag (fields x n β base old ranks) i.val = true ↔ w.savedAt old i := by
  simp only [savedFlag,Bool.and_eq_true,passive_eq w,Bool.not_eq_true',decide_eq_false_iff_not]
  rfl

theorem part_eq (w : Look R x P) (i j : Fin n) :
    parentKey (fields x n β base old ranks) i.val =
      parentKey (fields x n β base old ranks) j.val ↔ w.parts.ofAxis i = w.parts.ofAxis j := by
  rw [parent_eq w,parent_eq w,Fin.val_inj]
  exact ⟨fun q => Subtype.ext q,fun q => congrArg Subtype.val q⟩

end

end NR53.Front.Look.ScanEnv
