import NR53.BundleMetaInput
import NR53.BundleKeyPaid

/-! All fields used by a keyed pass are obtainable by a fixed number of scalar operations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {ρ : Fin n → ℕ} {base old ranks : Mem ℕ}
  {i j : Fin n} {k l β : ℕ}
open Reserve.ByKey

section
open Nested

theorem fixed_size : Fixed F (sizeOfData (F:=F)) := Fixed.var.fst.fst.snd.snd.fst
theorem fixed_group : Fixed F (fun v : Fields F × ℕ => parentKey v.1 v.2) :=
  fixed_stageKey Fixed.left.fst.fst Fixed.right
theorem fixed_pass : Fixed F (fun v : Fields F × ℕ => passive v.1 v.2) :=
  (rate_cost Fixed.left.fst.fst.fst Fixed.right).sameInt (.int 1)
theorem fixed_move : Fixed F (fun v : Fields F × ℕ => moving v.1 v.2) :=
  fixed_oldAt Fixed.left.fst.fst.fst Fixed.right
theorem fixed_saved : Fixed F (fun v : Fields F × ℕ => savedFlag v.1 v.2) :=
  fixed_pass.both (((Fixed.left.snd.snd.fst.get Fixed.right).eq (.num 0)).neg)
theorem fixed_weight : Fixed F (fun v : Fields F × ℕ => weightOf v.1 v.2) :=
  Fixed.left.snd.fst.get Fixed.right
theorem fixed_earlier : Fixed F (fun v : Fields F × ℕ => earlier v.1 v.2) :=
  (Fixed.left.seq fixed_size).dec (Fixed.left.snd.snd.snd.get Fixed.right)

end

/-! Build both directories using one list per actual child, splitting by side and testing a single velocity. -/
def rosterSide (b : Fields F) (v : Bool) :=
  lists (childKey b) (fun i => passive b i && decide (side b i = v)) id (sizeOfData b)

def rosters (b : Fields F) : Bundle.Directory := (rosterSide b true,rosterSide b false)

theorem roster_ok (w : Look R x P) : w.Roster (rosters (fields x n β base old ranks)) := by
  intro v k
  let b := fields x n β base old ranks
  rw [show Bundle.choose (rosters b) v = rosterSide b v by cases v <;> rfl]
  obtain ⟨e,d⟩ := list_spec (childKey b) (fun i => passive b i && decide (side b i = v)) id n
  refine ⟨e k,fun i => (d k i).trans ?_⟩
  constructor
  · rintro ⟨j,l,p,t,rfl⟩
    let h : Fin n := ⟨j,l⟩
    rw [Bool.and_eq_true,decide_eq_true_eq] at p
    exact ⟨h,rfl,(child_eq w h).symm.trans t,(passive_eq w h).mp p.1,(side_eq w h).symm.trans p.2⟩
  rintro ⟨j,rfl,d,g,t⟩
  exact ⟨j.val,j.isLt,Bool.and_eq_true _ _ |>.mpr ⟨(passive_eq w j).mpr g,
    decide_eq_true ((side_eq w j).trans t)⟩,(child_eq w j).trans d,rfl⟩

/-! Read the highest-priority saved passive in every part, and the largest old priority among all axes. -/
def pinsOf (b : Fields F) := winners (parentKey b) (savedFlag b) (weightOf b) id (sizeOfData b)
def topsOf (b : Fields F) :=
  winners (parentKey b) (fun _ => true) (weightOf b) (childKey b) (sizeOfData b)

theorem pin_ok (w : Look R x P) :
    w.PeakPins base old (pinsOf (fields x n β base old ranks)) := by
  intro i q
  let b := fields x n β base old ranks
  have s : savedFlag b i.val = true := (saved_eq w i).mpr q
  obtain ⟨j,p,k,d,t⟩ := winner_for (parentKey b) (savedFlag b) (weightOf b) id i s
  refine ⟨j,(part_eq w j i).mp k,(saved_eq w j).mp p,?_,t i s rfl⟩
  rw [← parent_eq (β:=β) (base:=base) (old:=old) (ranks:=ranks) w i]
  exact d

theorem top_ok (w : Look R x P) (i : Fin n) :
    ∃ j, w.parts.ofAxis j = w.parts.ofAxis i ∧
      topsOf (fields x n β base old ranks) (w.guide.stage.pin i).val = (w.childHub j).val ∧
      ∀ k, w.parts.ofAxis k = w.parts.ofAxis i → base k.val ≤ base j.val := by
  let b := fields x n β base old ranks
  obtain ⟨j,_,k,d,t⟩ := winner_for (parentKey b) (fun _ => true) (weightOf b) (childKey b) i rfl
  refine ⟨j,(part_eq w j i).mp k,?_,fun v l => t v rfl ((part_eq w v i).mpr l)⟩
  rw [← parent_eq (β:=β) (base:=base) (old:=old) (ranks:=ranks) w i]
  exact d.trans (child_eq w j)

/-! The light child lists are indexed by the old stage pin. All opened active parts have that very pin as key. -/
def lightsOf (b : Fields F) := lists (parentKey b) (tags b) id (sizeOfData b)

theorem light_spec (w : Look R x P) (i : Fin n) :
    let b := fields x n β base old ranks
    Exact (lightsOf b (w.guide.stage.pin i).val) ∧
    ∀ k, hit (lightsOf b (w.guide.stage.pin i).val) k ↔
      ∃ j : Fin n, j.val = k ∧ w.parts.ofAxis j = w.parts.ofAxis i ∧ flagsAt x n j.val = true := by
  let b := fields x n β base old ranks
  obtain ⟨e,h⟩ := list_spec (parentKey b) (tags b) id n
  dsimp only
  rw [← parent_eq (β:=β) (base:=base) (old:=old) (ranks:=ranks) w i]
  refine ⟨e _,fun l => (h _ l).trans ?_⟩
  constructor
  · rintro ⟨j,u,v,t,rfl⟩
    exact ⟨⟨j,u⟩,rfl,(part_eq w _ i).mp t,v⟩
  rintro ⟨j,rfl,t,v⟩
  exact ⟨j.val,j.isLt,v,(part_eq w _ i).mpr t,rfl⟩

theorem outline_ok (w : Look R x P) :
    let b := fields x n β base old ranks
    w.Outline base (topsOf b) (lightsOf b) := by
  let b := fields x n β base old ranks
  have k (i : Fin n) (a : w.guide.active i) (o : w.opening (w.parts.ofAxis i)) :
      w.guide.stage.pin i = i := (w.low_active a (by rw [w.shortening i o];decide)).2
  constructor
  · exact fun i => (list_spec (parentKey b) (tags b) id n).1 _
  · intro i a o
    have f := (light_spec (β:=β) (base:=base) (old:=old) (ranks:=ranks) w i).2
    rwa [k i a o] at f
  intro i a o
  have t := top_ok (β:=β) (base:=base) (old:=old) (ranks:=ranks) w i
  rwa [k i a o] at t

/-! The largest inverted rank of an active axis is the first active member of its part. -/
def headsOf (b : Fields F) :=
  winners (parentKey b) (moving b) (earlier b) (fun i => i+1) (sizeOfData b)

theorem head_ok (q : w.Ranks ρ ranks) :
    w.HeadsAt ρ (headsOf (fields x n β base old ranks)) := by
  let b := fields x n β base old ranks
  constructor
  · intro j u
    rcases ByKey.winner (parentKey b) (moving b) (earlier b) (fun i => i+1) n j.val with
      ⟨v,_⟩|⟨k,h,p,r,s,_⟩
    · exact (u v).elim
    let i : Fin n := ⟨k,h⟩
    have eq : (w.guide.stage.pin i).val = j.val := (parent_eq w i).symm.trans r
    exact ⟨i,(w.setup_old β i).mp p,Fin.ext eq,s⟩
  intro i a
  have h : moving b i.val = true := (w.setup_old β i).mpr a
  obtain ⟨j,r,k,g,t⟩ := winner_for (parentKey b) (moving b) (earlier b) (fun i => i+1) i h
  have v := (w.setup_old β j).mp r
  refine ⟨j,v,(part_eq w j i).mp k,?_,?_⟩
  · have a' : n-ranks i.val ≤ n-ranks j.val := t i h rfl
    have := q i a
    have := q j v
    omega
  rw [← parent_eq (β:=β) (base:=base) (old:=old) (ranks:=ranks) w i]
  exact g

/-! The physical assembly retains separate tables for heads, pins and the last child of each part. -/
abbrev Tables := (Mem ℕ × Mem ℕ) × (Mem ℕ × Reserve.Index) × Bundle.Directory × Mem Bool

def build (b : Fields F) : Tables :=
  ((headsOf b,pinsOf b),(topsOf b,lightsOf b),rosters b,tags b)

structure Built (w : Look R x P) (ρ : Fin n → ℕ) (base old : Mem ℕ) (y : Tables) : Prop where
  heads : w.HeadsAt ρ y.1.1
  pins : w.PeakPins base old y.1.2
  outline : w.Outline base y.2.1.1 y.2.1.2
  roster : w.Roster y.2.2.1
  flags : y.2.2.2 = flagsAt x n

theorem build_ok (h : w.Ranks ρ ranks) :
    Built w ρ base old (build (fields x n β base old ranks)) :=
  ⟨head_ok h,pin_ok w,outline_ok w,roster_ok w,rfl⟩

end NR53.Front.Look.ScanEnv
