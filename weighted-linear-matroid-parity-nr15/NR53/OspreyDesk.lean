import NR53.HeraldFields
import NR53.SkylarkFixed
import NR53.BundleReuseCards

/-! One link per old index and one status record per live group determine the fields used by the scan. -/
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

abbrev GroupPanel (F : Type) := Mem ℕ × Mem (Front.Card F)

def statusCard (F : Type) [Field F] (k : ℕ) (v : ℤ) : Front.Card F :=
  ((k,if v = 0 then 0 else 1,decide (1 ≤ v)),0,0,0)

def portAt (a : PriceIndex) (i : ℕ) := a.1.1 i + 1

def statusAt (F : Type) [Field F] (a : PriceIndex) (k : ℕ) :=
  statusCard F k (groupSlope a k)

structure PanelFor (w : Look R x P) (a : PriceIndex) (z : GroupPanel F) : Prop where
  links : ∀ i : Fin n, z.1 i.val = portAt a i.val
  active : ∀ i : Fin n, let k := (w.guide.stage.pin i).val
    z.2 k = statusAt F a k
  outside : ∀ i, n ≤ i → z.1 i = 0 ∧ z.2 i = zeroCard 0

def panelConfig (n m β : ℕ) (owners : Mem ℕ) (z : GroupPanel F) : Reserve.Config F :=
  ((((n,m),owners,fun _ _ => 0,fun _ => 0),(fun _ => (false,0,0)),z.1,z.2),m,n,β)

def panels (n β : ℕ) (x : Cabinet F) (z : GroupPanel F) :=
  panelConfig n x.1.1.1.1.1.2 β x.1.1.1.1.2.1 z

def ReadSame (u v : Front.Card F) :=
  u.1.2 = v.1.2 ∧ (u.1.2.2 = true → u.1.1 = v.1.1)

/-! Populate only the n available indices at first entry. -/
section

def startPanel (F : Type) [Field F] (n : ℕ) (a : PriceIndex) : GroupPanel F :=
  (tab 0 n (portAt a),tab (zeroCard 0) n (statusAt F a))

theorem panel_initial (w : Look R x P) (a : PriceIndex) :
    PanelFor w a (startPanel F n a) := by
  refine ⟨fun i => tab_in _ _ i.isLt,fun i => tab_in _ _ (w.guide.stage.pin i).isLt,?_⟩
  exact fun _ l => ⟨tab_out _ _ l,tab_out _ _ l⟩

variable {a₆ : X → PriceIndex} {i₆ : X → ℕ} {q₆ : X → ℤ}

theorem fixed_statusCard (k : Fixed F i₆) (v : Fixed F q₆) :
    Fixed F (fun x => statusCard F (i₆ x) (q₆ x)) := by
  have h := Fixed.by_test (v.sameInt (.int 0)) (Fixed.num 0) (Fixed.num 1)
  exact (k.pair (h.pair ((Fixed.int 1).le v))).pair
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))

theorem fixed_statusAt (a : Fixed F a₆) (k : Fixed F i₆) :
    Fixed F (fun x => statusAt F (a₆ x) (i₆ x)) :=
  fixed_statusCard k (fixed_groupSlope a k)

theorem fixed_portAt (a : Fixed F a₆) (k : Fixed F i₆) :
    Fixed F (fun x => portAt (a₆ x) (i₆ x)) :=
  (a.fst.fst.get k).inc (.num 1)

theorem fixed_nullCard : Fixed F (fun _ : X => zeroCard (F:=F) 0) :=
  ((Fixed.num 0).pair ((Fixed.num 0).pair (.bit false))).pair
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.lit 0)))

end

/-! The initial status table is built with two loops over the axes. -/
theorem start_panel_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (ℕ × PriceIndex) (GroupPanel F)) (C : ℕ), ∀ n a,
      (p.run (n,a)).1 = startPanel F n a ∧ (p.run (n,a)).2 ≤ C*(n+1) := by
  let T := fun v : ℕ × PriceIndex => ((v.1+1:ℕ):ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have l (v : ℕ × PriceIndex) : (v.1:ℝ) ≤ T v := Nat.cast_le.mpr (Nat.le_succ _)
  have z := Fixed.var (F:=F) (X:=ℕ × PriceIndex)
  have r := Fixed.var (F:=F) (X:=(ℕ × PriceIndex) × ℕ)
  have b := z.fst.payTab (.num 0) (fixed_portAt r.fst.snd r.snd) id h l
  have g := z.fst.payTab fixed_nullCard (fixed_statusAt r.fst.snd r.snd) id h l
  obtain ⟨p,C,q⟩ := b.pair g
  exact ⟨p,C,fun n a => ⟨(q (n,a)).1,by
    exact_mod_cast (show ((p.run (n,a)).2:ℝ) ≤ (C:ℝ)*((n+1:ℕ):ℝ) from (q (n,a)).2)⟩⟩

end NR53.Front.Look.ScanEnv
