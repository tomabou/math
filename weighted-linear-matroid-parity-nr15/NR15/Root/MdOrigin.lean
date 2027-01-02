import NR15.Root.MdUndoTime
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀

variable {p : Fin n}

open NR53.Nested
variable {b₀ : Mem Bool} {R : Grid F}

open NR53.Wedge.Spin.Deferred.Nested.Cut

variable {M : ℕ} {V₀ : Grid F}
local notation "χ₀" => fun i : Fin n => b₀ i.val
local notation "lower" => heavy n κ b₀ (sort N H a)
local notation "upper" => heavy n κ b₀ (sort N H H)
local notation "low" => scaleAt n κ b₀ D (sort N H a)
local notation "high" => scaleAt n κ b₀ D (sort N H H)

theorem opening_in {R : Grid F} (w : Inside κ pick K χ R) (v : Alt K) :
    Complete κ pick K χ L 0 (blank R) := by
  refine ⟨v,?_,?_,fun _ _ _ _ _ _ => rfl⟩
  · intro i j e x
    rw [runAt,ite_eq_left rfl,start_at]
    exact w i j e x
  intro i j t e h y
  rw [runAt,ite_eq_left rfl] at y
  omega

theorem surveyed_in (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
    (g : ∀ t < κ.1, m t = true ↔ pick t)
    (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Inside κ pick K χ R) :
    Survey κ pick K χ (scheduled (levelData n κ p₀ L b₀ m) (blank R)) := by
  let x := levelData n κ p₀ L b₀ m
  let V := scan (blank R) x.next
  have e (k) (w : k ≤ L.1) : Complete κ pick K χ L k (V k) := by
    induction k with
    | zero => exact opening_in b a
    | succ k ih => exact (ih (Nat.le_of_succ_le w)).progress z₀ h g c w
  constructor
  · intro i j t r v
    apply (e _ le_rfl).stored i j t r v
    obtain ⟨k,w,_,p⟩ := z₀.covers h v.bound v.chosen
    have y : L.1 ≠ 0 := by omega
    rw [runAt,ite_eq_right y]
    rcases (Nat.le_sub_one_of_lt w).eq_or_lt with d|d
    · rw [d] at p;omega
    exact Nat.lt_succ_of_le (p.trans ((z₀.ordered h d (by omega)).le.trans
      (z₀.nonempty _ (by omega))))
  intro i j r v
  suffices y : ∀ k ≤ L.1, (V k).2.2 i.val j.val = false from y _ le_rfl
  intro k w
  induction k with
  | zero => rfl
  | succ k ih =>
    have u := ih (Nat.le_of_succ_le w)
    have y : together (window κ p₀ L k) i.val j.val = false := by
      refine Bool.eq_false_iff.mpr fun t => ?_
      obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp t
      exact v ⟨_,z₀.bound h w,(z₀.last w).2.2,a,b⟩
    change (peek (proceed n κ p₀ L b₀ m k (V k)) i.val j.val).2.2 = false
    rw [proceeded,mixed]
    split <;> simp [peek,writeCell,u,y]

theorem survey_in (h : Raw n χ κ D p₀)
    (g : Picked κ.1 D pick m) (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Inside κ pick K χ R) :
    Survey κ pick K χ (process n κ D p₀ b₀ m R) :=
  surveyed_in g.partition h g.reads c a b

variable {above below : ℕ → Prop} {V₀ : Grid F} {m₀ : Mem Bool}

theorem observed_in (h : Raw n χ κ D p₀)
    (v : Stacks n κ below above (fun _ => True))
    (y : Picked κ.1 D below m) (z : Picked κ.1 D above m₀)
    (c : ∀ i : Fin n, b₀ i.val = χ i)
    (a : Alt K) (b : Inside κ below K χ R)
    (d : Match.Lined χ (through κ below K κ.1) V₀) :
    ContactsAt κ χ K (observe n κ D p₀ b₀ m m₀ R V₀) := by
  have g := survey_in h y c a b
  have B := z.partition
  have H := through_alt a κ below κ.1
  constructor
  · intro i j t r s w
    have q := (c i).trans r
    rw [observe,tabRows_eq _ q j,choose]
    rcases (v.covers _ w.bound).mp trivial with e | e
    · have f : Meeting κ below i j t := ⟨w.bound,e,w.left,w.right,fun x h _ => w.first x h trivial⟩
      obtain ⟨u,p⟩ := g.found i j t r f
      rw [u,ite_eq_left rfl,p,v.entry h w.bound e a w.left w.right]
    have f : Meeting κ above i j t := ⟨w.bound,e,w.left,w.right,fun x h _ => w.first x h trivial⟩
    have u : ¬Shared κ below i j := by
      rintro ⟨l,p,z,x,y⟩
      rcases lt_or_ge l t with l' | l'
      · exact w.first l l' trivial x y
      exact v.separate _ w.bound e _ p z (h.nested l' p w.left x)
    rw [g.absent i j r u,ite_eq_right Bool.false_ne_true,showAll,lookup_eq q,
      B.visible h d H c f r s,v.exit h w.bound e a w.left w.right]
  intro i j r s w
  have q := (c i).trans r
  have u (p : ℕ → Prop) : ¬Shared κ p i j := by
    rintro ⟨k,t,_,x,y⟩
    exact w ⟨k,t,trivial,x,y⟩
  rw [observe,tabRows_eq _ q j,choose,g.absent i j r (u _),ite_eq_right Bool.false_ne_true,
    showAll,lookup_eq q,B.absent h d H c r s (u _),v.transport h le_rfl]


def smallData (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (V : Grid F) : Grid F :=
  let y := tags (scaleAt n κ b D (sort N H H))
  recover n κ D p₀ b (Raw.complement κ.1 y) (raiseUp n N H a M κ D p₀ b V)

def viewAll (n N H a M : ℕ) (κ : Replace.Packet F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (b : Mem Bool) (V : Grid F) :=
  let r := smallData n N H a M κ D p₀ b V
  (r,reveal n N H a M κ D p₀ b r V)

namespace Layout
variable (z₀ : Layout n N H a M κ D p₀ b₀)
include z₀

theorem origin (t : Alt K) (b : Match.Lined (χ₀) (lowTable κ b₀ N H a K) V₀) :
    Inside κ (fun k => ¬upper k) K (χ₀) (smallData n N H a M κ D p₀ b₀ V₀) :=
  recovered z₀.raw z₀.raw.picked_low (fun _ => rfl) t (z₀.motion b)

theorem viewAll_ok (t : Alt K) (b : Match.Lined (χ₀) (lowTable κ b₀ N H a K) V₀) :
    ContactsAt κ (χ₀) K (viewAll n N H a M κ D p₀ b₀ V₀).2 :=
  observed_in z₀.raw over_divides z₀.raw.picked_low z₀.raw.picked_high
    (fun _ => rfl) t (z₀.origin t b) (z₀.motion b)

end Layout

end NR15.Root.Slice
