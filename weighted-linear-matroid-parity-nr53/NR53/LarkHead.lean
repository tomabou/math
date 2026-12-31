import NR53.GladeRun
import NR53.GladeSpec

/-! One candidate competes against one currently stored active axis using live order keys. -/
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

def TipValid (w : Look R x P) (v : Mem ℕ) :=
  ∀ k : Fin n, v k.val ≠ 0 →
    ∃ i, w.guide.active i ∧ w.guide.stage.pin i = k ∧ v k.val = i.val+1

def CoversTip (w : Look R x P) (ρ : Fin n → ℕ) (v : Mem ℕ) (i : Fin n) :=
  ∃ j, w.guide.active j ∧ w.guide.stage.pin j = w.guide.stage.pin i ∧
    ρ j ≤ ρ i ∧ v (w.guide.stage.pin i).val = j.val+1

def compete (g : Log.Book) (v i : ℕ) :=
  if v = 0 then i+1 else
    if Log.address g i < Log.address g (v-1) then i+1 else v

def promote (g : Log.Book) (b v : Mem ℕ) (i : ℕ) :=
  if Log.member g i then store v (b i) (compete g (v (b i)) i) else v

def holdTip (g : Log.Book) (b v : Mem ℕ) (k : ℕ) :=
  let i := v k - 1
  if Log.member g i && decide (b i = k) then v k else 0

def dismiss (a b v : Mem ℕ) (g : Log.Book) (d : Ids) :=
  overWrite v (holdTip g b v) (keyList a d)

def settleTips (a b v : Mem ℕ) (g : Log.Book) (d : Ids) :=
  NR53.Tape.fold (promote g b) (dismiss a b v g d) d

theorem tip_address (a : Log.Shows k T g w.dye w.ranksIn ρ₁)
    (p : w.guide.active i) (q : w.guide.active j₀) :
    Log.address g i.val < Log.address g j₀.val ↔ ρ₁ i < ρ₁ j₀ :=
  a.order i (mem_filter.mpr ⟨mem_univ _,p⟩) j₀ (mem_filter.mpr ⟨mem_univ _,q⟩)

/-! All choices among candidates use single addresses and scalar comparisons. -/
section
variable {f₀ : X → Log.Book} {d₁ d₂ : X → Mem ℕ} {i₅ k₆' : X → ℕ}

theorem fixed_compete (g : Fixed F f₀) (b : Fixed F k₆') (u : Fixed F i₅) :
    Fixed F (fun x => compete (f₀ x) (k₆' x) (i₅ x)) := by
  have p := u.inc (.num 1)
  exact Fixed.by_test (b.eq (.num 0)) p
    (Fixed.by_test ((Log.fixed_address g u).lt (Log.fixed_address g (b.dec (.num 1)))) p b)

theorem fixed_promote (g : Fixed F f₀) (b : Fixed F d₁) (v : Fixed F d₂) (u : Fixed F i₅) :
    Fixed F (fun x => promote (f₀ x) (d₁ x) (d₂ x) (i₅ x)) :=
  (Log.fixed_member g u).branch (v.put (b.get u) (fixed_compete g (v.get (b.get u)) u)) v

theorem fixed_holdTip (g : Fixed F f₀) (b : Fixed F d₁) (v : Fixed F d₂) (u : Fixed F i₅) :
    Fixed F (fun x => holdTip (f₀ x) (d₁ x) (d₂ x) (i₅ x)) := by
  have i := (v.get u).dec (.num 1)
  exact ((Log.fixed_member g i).both ((b.get i).eq u)).branch (v.get u) (.num 0)

end

/-! Compute the seeds and scan the edit list in linear time. -/
abbrev TipInput := (Mem ℕ × Mem ℕ) × Mem ℕ × Log.Book × Ids

def firstTips (z : TipInput) := dismiss z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2
def tipOut (z : TipInput) := settleTips z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2
def tipFee (z : TipInput) : ℝ := (z.2.2.2.1+1:ℕ)

theorem tip_room : Budget tipFee := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
theorem tip_fit (z : TipInput) : (z.2.2.2.1:ℝ) ≤ tipFee z := Nat.cast_le.mpr (Nat.le_succ _)

theorem paid_firstTips : Paid F id firstTips tipFee := by
  have a := Paid.input (F:=F) (a:=id (α:=TipInput)) (T:=tipFee)
  have z := Fixed.var (F:=F) (X:=TipInput × ℕ)
  have d := paid_keyList a.fst.fst a.snd.snd.snd tip_room tip_fit
  apply paid_overWrite (u:=fun i : TipInput => holdTip i.2.2.1 i.1.2 i.2.1)
    a.snd.fst d tip_room (U:=fun _ => 1) (fun _ => le_rfl)
  · exact fun i => by rw [mul_one];exact tip_fit i
  exact (fixed_holdTip z.fst.snd.snd.fst z.fst.fst.snd z.fst.snd.fst z.snd).paid _ (fun _ => le_rfl)

theorem paid_tipOut : Paid F id tipOut tipFee := by
  have a := Paid.input (F:=F) (a:=id (α:=TipInput)) (T:=tipFee)
  have z := Fixed.var (F:=F) (X:=TipInput × Mem ℕ × ℕ)
  apply NR53.Tape.paid_fold (f:=fun i : TipInput => promote i.2.2.1 i.1.2)
    tip_room (U:=fun _ => 1) (fun _ => le_rfl) a.snd.snd.snd paid_firstTips
  · exact fun i => by rw [mul_one];exact tip_fit i
  exact (fixed_promote z.fst.snd.snd.fst z.fst.fst.snd z.snd.fst z.snd.snd).paid _
    (fun _ => le_rfl)

end NR53.Front.Look.ScanEnv
