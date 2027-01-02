import NR15.Root.MdOutside
import NR53.ArchiveCost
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

def path (κ : Replace.Packet F) (i : ℕ) := enumerate (fun t => places κ t i) κ.1

def locate (κ : Replace.Packet F) (q : Ids) (j : ℕ) :=
  let h := Front.Archive.cut q.1 fun t => places κ (q.2 t) j
  if h < q.1 then q.2 h else κ.1

local notation "w₀" => work n κ b₀ R

theorem found (v : Match.Straight n χ κ)
    (a : (w₀).1.shape.First t i.val j.val) :
    locate κ (path κ i.val) j.val = t := by
  let f := path κ i.val
  let g := fun x => places κ (f.2 x) j.val
  let u := Front.Archive.cut f.1 g
  have r : Lists (fun t => places κ t i.val) κ.1 f := enumerate_spec _ _
  have p : Front.Archive.Split f.1 g u := by
    apply Front.Archive.split_of_monotone
    intro x y b h q
    rcases b.eq_or_lt with l|l
    · exact l ▸ q
    have e : f.2 x < f.2 y := Pages.enum_lt _ _ l h
    obtain ⟨w,c⟩ := r.valid _ h
    exact ((v.ordered.monotone _ _ e w).resolve_right
      (fun a => Set.disjoint_left.mp a (show i ∈ zone (f.2 y) from c)
        (r.valid _ (l.trans h)).2)) (show j ∈ zone (f.2 x) from q)
  have lt (h : u < f.1) : t ≤ f.2 u := by
    obtain ⟨w,c⟩ := r.valid _ h
    exact a.minimal (.inr ⟨w,(view w i).mpr c⟩) (.inr ⟨w,(view w j).mpr (p.after _ le_rfl h)⟩)
  change (if u < f.1 then f.2 u else κ.1) = t
  rcases (show t ≤ κ.1 from a.bound).eq_or_lt with b|b
  · have y : ¬u < f.1 := fun h => (lt h).not_gt ((r.valid _ h).1.trans_eq b.symm)
    rw [ite_eq_right y,b]
  have c := (view (R:=R) (b₀:=b₀) b i).mp (a.left.resolve_left b.ne).2
  have d := (view (R:=R) (b₀:=b₀) b j).mp (a.right.resolve_left b.ne).2
  obtain ⟨y,w,s⟩ := r.all _ b c
  have v : g y = true := by unfold g;rw [s];exact d
  have x : u ≤ y := le_of_not_gt (fun q => Bool.false_ne_true ((p.before _ q).symm.trans v))
  rw [ite_eq_left (x.trans_lt w)]
  refine le_antisymm ?_ (lt (x.trans_lt w))
  rw [← s]
  rcases x.eq_or_lt with z|z
  · rw [z]
  exact (Pages.enum_lt _ _ z w).le

namespace Partition
variable (z₀ : Partition D pick L) (h : Raw n χ κ D p₀)
include z₀ h
local notation "W₀" => work n (φ) b₀ R

theorem prefix_eq (w : k ≤ L.1) (v : Alt K) :
    through (φ) (fun _ => True) K k = through κ pick K (runAt L k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext i j
    have r := (z₀.proper h (show k < L.1 from w)).diag
    rw [through,taken trivial,Matrix.mul_inv_rev,← transport_comp,Reel.step,
      invert_change r,change_contact,z₀.post h w v]
    have e := ih (Nat.le_of_succ_le w)
    have t := (through_alt v κ pick (runAt L k)).diagonal (tip (hi₀ k))
    unfold through at e t ⊢
    rw [e,pivot (show k < L.1 from w),t]
    simp only [changed,Pi.neg_apply,mul_zero,add_zero]
    ring

theorem root_eq (v : Alt K) :
    through (φ) (fun _ => True) K L.1 = through κ pick K κ.1 := by
  rw [z₀.prefix_eq h le_rfl v]
  symm
  apply hold κ K
  · rw [runAt]
    split
    · exact Nat.zero_le _
    next y => exact z₀.bound h (Nat.sub_lt (Nat.pos_of_ne_zero y) Nat.zero_lt_one)
  intro t a b c
  obtain ⟨k,w,u,g⟩ := z₀.covers h b c
  rw [runAt,ite_eq_right (by omega)] at a
  have y : hi₀ k ≤ hi₀ (L.1-1) := by
    rcases (Nat.le_sub_one_of_lt w).eq_or_lt with e|e
    · rw [e]
    exact (z₀.ordered h e (by omega)).le.trans (z₀.nonempty _ (by omega))
  omega

theorem earliest (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : Meeting κ pick i j t) : (W₀).1.shape.First k i.val j.val := by
  have r := (z₀.intervals h w a b le_rfl).2
  have c : i ∈ place k := by rw [Hull.mask w];exact r u.left
  have d : j ∈ place k := by rw [Hull.mask w];exact r u.right
  have e : k < (φ).1 := w
  refine ⟨.inr ⟨w,(view e i).mpr c⟩,.inr ⟨w,(view e j).mpr d⟩,?_⟩
  intro l x f y
  have t₀ : l < L.1 := x.trans w
  rw [view (κ:=φ) t₀,Hull.mask t₀] at f y
  exact u.first _ ((z₀.ordered h x w).trans_le a) (z₀.last t₀).2.2 f y

theorem fallback (v : ¬ Shared κ pick i j) : (W₀).1.shape.First L.1 i.val j.val := by
  refine ⟨.inl rfl,.inl rfl,?_⟩
  intro k w x y
  rw [view (κ:=φ) w,Hull.mask w] at x y
  exact v ⟨_,z₀.bound h w,(z₀.last w).2.2,x,y⟩

theorem along (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (v : Meeting κ pick i j t) (e : earlyRow κ L p₀ k i j ≠ 0) :
    Meeting κ pick (tip (hi₀ k)) j t := by
  have l := (h.proper v.bound).pivot
  rw [z₀.pin h w a b] at l
  refine ⟨v.bound,v.chosen,l,v.right,?_⟩
  unfold earlyRow at e
  split at e
  · contradiction
  next y =>
    obtain ⟨d,f,g⟩ := z₀.present h w e
    have q := f.trans_lt (z₀.bound h w)
    have r := (h.proper q).pivot
    rw [z₀.pin h w d f] at r
    intro s b₁ c₁ p₁ z
    rcases le_total s (loc k i.val) with h₀|h₀
    · exact y (h.nested h₀ q p₁ r z)
    have m := (h.proper q).inside _ (g.trans_ne e)
    exact v.first _ b₁ c₁ (h.nested h₀ (b₁.trans v.bound) r p₁ m) z

end Partition

end NR15.Root.Slice
