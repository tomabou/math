import NR15.Root.MdQueryPile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Needles
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}
variable {χ : Fin n → Bool}

def board (n : ℕ) (κ : Replace.Packet F) : Pack.Board :=
  (((κ.1,κ.2.1.2),fun _ => false,0,fun _ => 0),n)

structure Bound (n : ℕ) [NeZero n] (χ : Fin n → Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) : Prop extends Raw n χ κ D p₀ where
  pos : ∀ k < κ.1, 0 < (κ.2.1.2 k).2.2.2.1

abbrev Sheet (F : Type) := (ℕ × Replace.Packet F) × (Postorder.Split.Table × Mem ℕ) ×
  Pack.Times × Grid ℤ

namespace Sheet
variable (z : Sheet F)
abbrev width := z.1.1
abbrev tape := z.1.2
abbrev bands := z.2.1.1
abbrev addr := z.2.1.2
abbrev times := z.2.2.1
abbrev clock := z.2.2.1.2.1
abbrev first := z.2.2.1.2.2
abbrev ages := z.2.2.2

def place (i k : ℕ) :=
  let p := z.addr (k*z.width+i)
  if pt z.bands k ≤ p ∧ p < pt z.bands (k+1) then p else Runs.tip z.bands k

def date (i k : ℕ) :=
  let j := z.place i k+1
  (z.ages i 0 - z.ages i k) + (z.clock j - z.clock (min j (z.first k i)))
def payment (i k : ℕ) := jump z.tape (z.place i k) i
def walk (i : ℕ) := scan (fun _ => ((0:ℤ),(0:F))) fun k u =>
  store u k (z.date i k, (if k = 0 then 0 else (u (k-1)).2)+z.payment i k)
def track (i : ℕ) :=
  let u := z.walk i z.bands.1
  store u z.bands.1 (z.ages i 0, if z.bands.1 = 0 then 0 else (u (z.bands.1-1)).2)
def columns : Mem (Pile F) :=
  tab (encode 0 (fun _ => (0,0))) z.width (fun i => encode z.bands.1 (z.track i))
end Sheet

def decorate (n : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table) (p₀ : Mem ℕ) :
    Sheet F :=
  let c := Pack.Clocks (board n κ) D
  ((n,κ),(D,p₀),c,Pack.ages c n)

local notation "data" => decorate n κ D p₀
local notation "pkt" => board n κ
local notation "loc" => Sheet.place (data)

open Pack

theorem portion {a₀ : Pack.Board} {d : Postorder.Split.Table} {i : ℕ}
    (g : Pieces a₀.1 a₀.span r d) (p : Pegged a₀.1 κ)
    (h : k < d.1) (e : i < a₀.span) :
    ∀ j, pt d k ≤ j → j ≤ pt d (k+1) →
      suffix κ i (pt d k) = suffix κ i j + (clock a₀.1 j -
        clock a₀.1 (min j (a₀.grid d k i))) := by
  let c := a₀.grid d k i
  obtain ⟨l,u,w⟩ := g.gate h e
  have q : ∀ j, pt d k ≤ j → j ≤ pt d (k+1) →
      suffix κ i (pt d k) = suffix κ i j + (clock a₀.1 j - clock a₀.1 (min j c)) := by
    intro j a v
    induction j,a using Nat.le_induction with
    | base => rw [min_eq_left l,sub_self,add_zero]
    | succ j a ih =>
      have b : j < a₀.1.count := lt_of_lt_of_le v (g.blocks.upper h)
      have f : κ.2.1.2 = a₀.1.flags := (congrArg Prod.snd p).symm
      rw [ih (by omega),suffix_succ _ _ j,f]
      change ∀ o, _ → _ → ((a₀.1.flags o).2.2.2.2 i = true ↔ c ≤ o) at w
      by_cases y : c ≤ j
      · rw [ite_eq_left ((w j a v).mpr y),min_eq_right y,
          min_eq_right (Nat.le_succ_of_le y),clock_next b]
        unfold Pack.delta
        ring
      rw [ite_eq_right (mt (w j a v).mp y),min_eq_left (by omega),min_eq_left (by omega)]
      ring
  exact q

namespace Bound
variable (v : Bound n χ κ D p₀)
include v

theorem pieces : Pieces (board n κ).1 n 0 D := by
  refine ⟨v.blocks,fun _ _ _ _ _ => rfl,?_,?_,?_⟩
  · intro k h o a b i e
    exact False.elim (Nat.not_lt_zero i e)
  · intro k h o p a b c i y
    intro z; exact v.inclusion h a b (by
      rw [← v.blocks.next h]
      exact Nat.lt_succ_of_le c) (show (⟨i,y⟩ : Fin n) ∈ Old.area n κ o from z)
  intro _ _ _ _ _ i e
  exact False.elim (Nat.not_lt_zero i e)

theorem place_in (u : k < D.1) :
    pt D k ≤ loc i.val k ∧ loc i.val k < pt D (k+1) := by
  by_cases g : pt D k ≤ p₀ (k*n+i.val) ∧ p₀ (k*n+i.val) < pt D (k+1)
  · change pt D k ≤ (if pt D k ≤ p₀ (k*n+i.val) ∧ p₀ (k*n+i.val) < pt D (k+1) then p₀ (k*n+i.val) else Runs.tip D k) ∧ (if pt D k ≤ p₀ (k*n+i.val) ∧ p₀ (k*n+i.val) < pt D (k+1) then p₀ (k*n+i.val) else Runs.tip D k) < pt D (k+1)
    rw [ite_eq_left g];exact g
  change pt D k ≤ (if pt D k ≤ p₀ (k*n+i.val) ∧ p₀ (k*n+i.val) < pt D (k+1) then p₀ (k*n+i.val) else Runs.tip D k) ∧ (if pt D k ≤ p₀ (k*n+i.val) ∧ p₀ (k*n+i.val) < pt D (k+1) then p₀ (k*n+i.val) else Runs.tip D k) < pt D (k+1)
  rw [ite_eq_right g]
  exact ⟨v.blocks.lower u,(v.blocks.next u).symm ▸ Nat.lt_succ_self _⟩

theorem place_eq (u : k < D.1) (a : pt D k ≤ o) (b : o < pt D (k+1))
    (e : jump κ o i.val ≠ 0) : loc i.val k = o := by
  have h : i.val ≠ (κ.2.1.2 o).1 := fun x => e (ite_eq_left x.symm)
  have y : κ.2.2 o i.val ≠ 0 := by simpa [jump,Ne.symm h] using e
  have f := v.sound.tracks k u o a b i.val
    (show i.val < κ.2.1.1 from i.isLt.trans_eq v.sound.width.symm) h y
  change p₀ (k*κ.2.1.1+i.val) = o at f
  rw [show κ.2.1.1 = n from v.sound.width] at f
  change (if pt D k ≤ p₀ (k*n+i.val) ∧ p₀ (k*n+i.val) < pt D (k+1)
    then p₀ (k*n+i.val) else Runs.tip D k) = _
  rw [f,ite_eq_left ⟨a,b⟩]

theorem growing (e : o ≤ t) (b : t ≤ κ.1) : ageAt κ i.val o ≤ ageAt κ i.val t := by
  induction t,e using Nat.le_induction with
  | base => exact le_rfl
  | succ t l ih =>
    rw [ageAt,ageAt,sum_range_succ]
    refine (ih (Nat.le_of_succ_le b)).trans (le_add_of_nonneg_right ?_)
    split
    · exact (v.pos _ b).le
    exact le_rfl

theorem changing (b : o < κ.1) (e : jump κ o i.val ≠ 0) :
    ageAt κ i.val o < ageAt κ i.val (o+1) := by
  have h : i.val ≠ (κ.2.1.2 o).1 := fun x => e (ite_eq_left x.symm)
  have y : κ.2.2 o i.val ≠ 0 := by simpa [jump,Ne.symm h] using e
  have w : i ∈ Old.area n κ o := by
    apply (v.proper b).inside
    have z : i ≠ Old.pin n κ o := fun f =>
      h ((congrArg Fin.val f).trans (v.tape.addr o b).symm)
    have t : (orderTag n κ).col o i = κ.2.2 o i.val := rectangle_in _ b i.isLt
    simpa [Old.delta,Wedge.offset,t,Skew.axis,z,Ne.symm z] using y
  rw [ageAt,ageAt,sum_range_succ,ite_eq_left (show (κ.2.1.2 o).2.2.2.2 i.val = true from w)]
  exact lt_add_of_pos_right _ (v.pos _ b)

theorem at_start (i : Fin n) : (data).ages i.val 0 = ageAt κ i.val κ.1 := by
  have g : (data).ages i.val 0 = suffix κ i.val (pt D 0) :=
    Pieces.age (a₀:=pkt) v.pieces (p:=rfl) (Nat.zero_le _) i.isLt
  rw [v.blocks.zero] at g
  simpa [suffix,ageAt] using g

theorem date_eq (i : Fin n) (u : k < D.1) :
    (data).date i.val k = ageAt κ i.val (loc i.val k+1) := by
  obtain ⟨l,r⟩ := v.place_in (i:=i) u
  have m : (data).ages i.val k = suffix κ i.val (pt D k) :=
    Pieces.age (a₀:=pkt) v.pieces (p:=rfl) u.le i.isLt
  have g := portion (a₀:=pkt) (κ:=κ) v.pieces rfl u i.isLt
    (loc i.val k+1) (by omega) r
  unfold Sheet.date
  rw [v.at_start,m,g]
  change ageAt κ i.val κ.1 - (suffix κ i.val (loc i.val k+1) + _) + _ = _
  change ageAt κ i.val κ.1 - (suffix κ i.val (loc i.val k+1) +
    (Pack.clock (pkt).1 (loc i.val k+1) - Pack.clock (pkt).1 (min (loc i.val k+1)
      ((pkt).grid D k i.val)))) +
    (Pack.clock (pkt).1 (loc i.val k+1) - Pack.clock (pkt).1 (min (loc i.val k+1)
      ((pkt).grid D k i.val))) = _
  unfold suffix
  ring
end Bound

end NR15.Root.Needles
