import NR53.OspreyDesk

/-! The two activity tests also recover the time-zero test, the wide flag and the current pivot of any wide group. -/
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

theorem CountsFor.status (g : CountsFor w a₇) (i : Fin n) :
    ReadSame (statusAt F a₇ (w.guide.stage.pin i).val) (controlAt x i.val) := by
  have v : rateAt (contact x) i.val = 0 ↔ w.guide.stage.level i = 0 := by
    rw [w.view.speed,w.guide.speed]
    exact Skew.Hubs.Echo.still (b:=w.guide.stage) (i:=i)
  have h : wideAt (contact x) i.val = true ↔ w.guide.stage.level i = 2 := w.grows_iff i
  have m : w.guide.stage.level i ≤ 2 := w.guide.stage.max i
  have u : decide (1 ≤ groupSlope a₇ (w.guide.stage.pin i).val) =
      wideAt (contact x) i.val := by
    rw [g.slope,Bool.eq_iff_iff,decide_eq_true_eq,h]
    split_ifs <;> omega
  simp only [ReadSame,statusAt,statusCard,controlAt,cardOf,u]
  refine ⟨congrArg (fun b : ℕ => (b,wideAt (contact x) i.val)) ?_,?_⟩
  · rw [g.slope]
    split_ifs <;> omega
  intro d
  have p := w.pin i
  rw [pinAt,ite_eq_left d] at p
  rw [ite_eq_left d,p]

/-! The physical lookup agrees even at unreferenced natural-number indices, so no out-of-range assumption is used. -/
section
variable {panel₀ : GroupPanel F}

theorem PanelFor.read (p : PanelFor w a₇ panel₀) (g : CountsFor w a₇) (k : ℕ) :
    ReadSame (panel₀.2 (Front.slot panel₀.1 k)) ((contact x).2.2.2 k) := by
  rw [control w]
  by_cases l : k < n
  · let i : Fin n := ⟨k,l⟩
    have e : Front.slot panel₀.1 k = (w.guide.stage.pin i).val := by
      change Front.slot panel₀.1 i.val = _
      rw [Front.slot,p.links,portAt,g.1.key,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel]
    rw [e,p.active,tab_in _ _ l]
    exact g.status i
  have q := p.outside k (le_of_not_gt l)
  rw [Front.slot,q.1,ite_eq_left rfl,q.2,tab_out _ _ (le_of_not_gt l)]
  exact ⟨rfl,fun _ => rfl⟩

theorem PanelFor.lookup (p : PanelFor w a₇ panel₀) (g : CountsFor w a₇) (β i : ℕ) :
    let u := (panels n β x panel₀).1
    let v := (setup x n β).1
    ReadSame (Front.lookup u.1 u.2 i) (Front.lookup v.1 v.2 i) :=
  p.read g (x.1.1.1.1.2.1 i)

/-! The status panel can replace a contact desk for all accesses performed by the scalar scan rules. -/
theorem PanelFor.matches (p : PanelFor w a₇ panel₀) (g : CountsFor w a₇) (β : ℕ) :
    ScanSame (panels n β x panel₀) (setup x n β) := by
  let v := (panels n β x panel₀).1
  let z := (setup x n β).1
  have h : wideAt v = wideAt z := funext fun k => congrArg Prod.snd (p.lookup g β k).1
  have f (i) (b : wideAt z i = true) : markAt v i = markAt z i :=
    (p.lookup g β i).2 (by change wideAt v i = true; rw [h,b])
  refine ⟨rfl,h,?_,?_⟩
  · funext k
    change pinAt v.1 v k = pinAt z.1 z k
    rw [pinAt,pinAt,h]
    split
    next q => exact f k q
    rfl
  funext k
  change rateAt v k = rateAt z k
  have e : (Front.lookup v.1 v.2 k).1.2.1 = (Front.lookup z.1 z.2 k).1.2.1 :=
    congrArg Prod.fst (p.lookup g β k).1
  rw [rateAt,rateAt,e,h]
  split
  · rfl
  split
  next q => rw [f k q]
  rfl

end

end NR53.Front.Look.ScanEnv
