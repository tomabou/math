import NR53.RestitchState
import NR53.RestartFamily

/-! Extend the active forest by the original pairs on the complement. These pairs are used only for the local correctness argument and do not enter the reconstructed solution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}
open Skew.Hubs Wedge.Replay
namespace Station
variable (e : Station x a tip root o α q P₀ f Q) (d : Setup x p tip root)

section

def group (α : Spin.Structure (Fin n)) (root f : Fin n → Fin n) := paste α.zone f root

abbrev Heads (α : Spin.Structure (Fin n)) (root f : Fin n → Fin n) := Restart.Main (group α root f)
abbrev Tails (α : Spin.Structure (Fin n)) (root f : Fin n → Fin n) := Restart.Tips (group α root f)
def active (α : Spin.Structure (Fin n)) (root f : Fin n → Fin n) :
    Set (Heads α root f) := {k | k.val ∈ α.zone}

def family (α : Spin.Structure (Fin n)) (root f : Fin n → Fin n)
    (q : Fin n → ℤ) (j : Fin n) (v : Fin n → F) (A : Form F (Fin n → F)) :
    Family F (Fin n) (Tails α root f) where
  B := tightMatrix q A
  c := Spin.atPrice q j v
  J i := biv (axis F i.val) (axis F (group α root f i.val))
  form := tight_alt q A
  dir _ := ⟨_,_,rfl⟩

theorem on (h : i ∈ α.zone) : group α root f i = f i := paste_left h
theorem off (h : i ∉ α.zone) : group α root f i = root i := ite_eq_right h

include e
theorem center (k : Heads α root f) (t : k ∈ active α root f) : k.val ∈ centers f α.zone :=
  ⟨t,(on t).symm.trans k.property⟩

include d
theorem same_zone (i : Fin n) : group α root f i ∈ α.zone ↔ i ∈ α.zone := by
  by_cases h : i ∈ α.zone
  · rw [on h]
    exact iff_of_true (e.split.inside _ h).1 h
  rw [off h]
  exact iff_of_false (fun u => h (e.closed _ u i (d.fixed i).symm)) h

theorem fixed (i : Fin n) :
    group α root f (group α root f i) = group α root f i := by
  by_cases h : i ∈ α.zone
  · rw [on ((e.same_zone d i).mpr h),on h]
    exact (e.split.inside i h).2
  rw [off (mt (e.same_zone d i).mp h),off h]
  exact d.fixed _

theorem other (k : Heads α root f) : ∃ i, group α root f i = k.val ∧ i ≠ k.val := by
  by_cases h : k.val ∈ α.zone
  · have u := e.center k h
    obtain ⟨i,b,y⟩ := (e.part _ u).badge.shelf.other
    exact ⟨i,(on (e.split.closed u b)).trans b,y⟩
  have g : root k.val = k.val := (off h).symm.trans k.property
  obtain ⟨i,b,y⟩ := d.mate _ g
  have r : i ∉ α.zone := fun u => h (e.closed i u _ (g.trans b.symm))
  exact ⟨i,(off r).trans b,y⟩

def hubs (e : Station x a tip root o α q P₀ f Q) (d : Setup x p tip root)
    (j : Fin n) (v : Fin n → F) (A : Form F (Fin n → F)) :
    Hubs (family α root f q j v A) (Heads α root f) where
  ofAxis i := ⟨group α root f i,e.fixed d _⟩
  hub := Subtype.val
  tip := Subtype.val
  own i := Subtype.ext i.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases c : group α root f i = i
    · exact .inl c.symm
    exact .inr ⟨⟨i,c⟩,rfl⟩
  exists_tip i := by
    obtain ⟨k,g,h⟩ := e.other d i
    exact ⟨⟨k,fun a => h (a.symm.trans g)⟩,Subtype.ext g⟩
  direction _ := rfl

end

/-! The local hub representation is an exact renaming of the child product. Membership, original owners and old page addresses agree on every active coordinate. -/
section
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)

include e d

theorem mem (i : Fin n) : (U).ofAxis i ∈ J ↔ i ∈ α.zone := e.same_zone d i

theorem area : domain U J = α.zone := Set.ext fun i => e.mem d i

theorem owned (h : i ∈ α.zone) : (U).hub ((U).ofAxis i) = f i := on h

theorem part_eq (k : Heads α root f) (h : k ∈ J) :
    {i | (U).ofAxis i = k} = Reader.part f k.val := by
  ext i
  constructor
  · intro r
    change (U).ofAxis i = k at r
    have b : i ∈ α.zone := (e.mem d (j:=j) (v:=v) (A:=A) i).mp (r.symm ▸ h)
    exact (e.owned d (j:=j) (v:=v) (A:=A) b).symm.trans (congrArg Subtype.val r)
  intro r
  exact Subtype.ext ((on (e.split.closed (e.center k h) r)).trans r)

include j v A in
theorem labels :
    Spin.Parallel P₀ (Join (fun k : Heads α root f => forget (Q k.val)) J) := by
  have b : Join (fun k : Heads α root f => forget (Q k.val)) J =
      Join (unnamed Q) (centers f α.zone) := by
    apply Join.names (f:=Subtype.val) (g:=(U).ofAxis)
    · exact fun k y => ⟨e.center k y,(U).own k,rfl⟩
    intro i h
    have y : (U).hub ((U).ofAxis i) = i := (e.owned d h.1).trans h.2
    exact ⟨(e.mem d i).mpr h.1,y⟩
  rw [b]
  exact e.raw

theorem badge (k : Heads α root f) (h : k ∈ J) :
    Badge a (book x p tip n o) σ q (x.pile n o) ((U).hub k) {i | (U).ofAxis i = k} (Q k.val) := by
  rw [e.part_eq d k h]
  exact (e.part k.val (e.center k h)).badge

theorem stars_ok (k : Heads α root f) (h : k ∈ J) :
    Realizes q σ (forget (Q k.val)) (stars F ((U).hub k) {i | (U).ofAxis i = k}) :=
  (e.badge d k h).shelf.real (odd _ _)

theorem slim : Slim U (side M) := by
  rw [paint_eq]
  intro k u
  by_cases h : k ∈ J
  · have y := (e.part _ (e.center k h)).thin
    rw [← e.part_eq d (j:=j) (v:=v) (A:=A) k h] at y
    exact y (fun _ z => u _ z)
  obtain ⟨i,r,z⟩ := e.other d k
  have b (w : Fin n) (m : group α root f w = k.val) : root w = k.val := by
    have l : w ∉ α.zone := fun y => h (show k.val ∈ α.zone from m ▸ (e.same_zone d _).mpr y)
    exact (off l).symm.trans m
  have a₀ := b k.val k.property
  refine ⟨k.val,i,fun u y => ?_⟩
  by_cases t : u = k.val
  · exact .inl t
  exact .inr (d.binary u k.val i ((b u (congrArg Subtype.val y)).trans a₀.symm)
    ((b _ r).trans a₀.symm) t z)

end

end Station

end NR53.Branched.Restitch
