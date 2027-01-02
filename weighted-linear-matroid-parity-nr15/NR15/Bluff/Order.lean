import NR15.Bluff.Write
import NR15.Bluff.Tally
import NR15.Ledge.Anchor
import NR15.Domino.Ids
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bay



open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
open NR15.Pier NR15.Pier.Item NR15.Root.High.Glide
open NR53.Phys.Reader NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open NR53.Branched.Rescan.Renew NR53.Wedge NR53.Phase
open NR15.Bay NR53.Repair.Actual.Forest NR53.Phys.Uncut
variable {x : Attempt F c} {Y : Type} {a : I → Y} {T : I → ℝ} {E : I → ℕ}
  {X : I → Attempt F c} {A : ∀ i, Return δ k (X i)}
variable {B : I → Mem ℕ} {U : I → ℕ}

open NR15.Boat NR15.Root.High.Logbook
variable {q : Run x} {a : Return δ k x} {key : Mem ℕ} {fare : ℕ}


open NR15.Shore NR15.Tangent
set_option maxHeartbeats 400000
set_option quotPrecheck false
open NR53.Phys.Bands NR53.Wedge.Spin NR15.Canopy NR53.Branched.Refill

open NR15.Bluff NR15.Jet
local notation "wo" => wide₀ x
local notation "wn" => wide₁ x
local notation "where₀" => tree₀ x
local notation "arr" => peeled x
local notation "pay₀" => Review.tollAt a.q.u.owner a.q.z.hit
local notation "P₀" => Old.area wo (peeled x)
variable {i j : Fin (wide₁ x)} {l : ℕ}


abbrev census (x : Attempt F c) := (Flip.build (Contact.feed (Bay.entry x))).2.1
abbrev release (x : Attempt F c) := (Contact.feed (Bay.entry x)).2

theorem census_count (x : Attempt F c) : (census x).1 ≤ 4*x.count := by
  have u := x.v.marked.permitted x.correct
  obtain ⟨_,_,_,_,p⟩ := Contact.ports u.initial.full (Mast.original u x.valid.clean)
    (Renew.masks (t₁ x) (reply x)) u.changes
  exact (Contact.used_count p).trans_le (Pier.count x.v.marked x.correct)

theorem census_ok (x : Attempt F c) : NR53.Lists (release x) (wide₀ x) (census x) := by
  unfold census Flip.build
  simp only [Jet.input_size]
  exact
    NR53.enumerate_spec _ _

theorem OriginMap.recorded (z : OriginMap a.q) (i : Fin wo) :
    release x i.val = true ↔ i ∈ z.hit := by
  have u := x.v.marked.permitted x.correct
  obtain ⟨_,_,_,h,p⟩ := Contact.ports u.initial.full (Mast.original u x.valid.clean)
    (Renew.masks (t₁ x) (reply x)) u.changes
  cases Contact.namesUnique z.id h
  exact (p.correct.mask i).trans List.mem_reverse

theorem sound₀ (x : Attempt F c) : Level.Sound (wide₀ x) (tree₀ x) := by
  obtain ⟨_,s⟩ := (Return.previous x).archive
  exact s.sound

theorem wide_pos (a : Return δ k x) : 0 < wide₁ x := by
  obtain ⟨_,s⟩ := a.current.archive
  have r : 0 < Digit.height a.frame := Pier.positive (t:=t₁ x) a.stored
  exact r.trans_le s.sound.bound

namespace Return
variable (a : Return δ k x)
abbrev owners := a.q.group.run.heads
abbrev punch : Punch := (wn,a.owners,mask x)
abbrev lineIn (key : Mem ℕ) : Line := (wn,Jet.index x,money a.punch,key)
abbrev book (key : Mem ℕ) : Bluff.Book F := (tree₀ x,census x,a.lineIn key)
abbrev log (key : Mem ℕ) := Bluff.table (a.book key)
abbrev back : Fin wo → Fin wn := Bluff.pick (a.lineIn (fun _ => 0)) (wide_pos a)

theorem addresses (i : Fin wn) : a.owners i.val = (a.q.u.owner i).val := by
  have p := a.q.trip.floor.lower.showAt
  rw [←p.owner]
  exact p.proper i

theorem money_ok (i : Fin wn) : money a.punch i.val = Review.tollAt a.q.u.owner a.q.z.hit i :=
  money_eq a.addresses a.q.z.label i
end Return


end NR15.Bay
