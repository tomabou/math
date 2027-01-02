import NR53.TieLabFeedEnter
import NR53.SparsePressPacket
import NR53.RestitchResumed

/-! The rebuilt request uses the actual changed board and all new sparse postorder runs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Feed
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open scoped Classical
open Wedge.Spin.ByOwner
open Nested.Seats
open Repair.Actual Repair.Actual.Forest
variable {lit : Mem Bool} {key : ℕ} {d₀ : Packing.IndexStack F}
open Restart Refill Postorder Postorder.Split
variable {old next : Mem Bool} {cap : ℕ} {Y₀ : Sheet F}
open Substitute.Pool
variable {c : Fin p → ℤ} {B₀ : Raise.Batch F}
open Contacts.Remap Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {solver : Sparse.Input F → Sparse.Stage F}
  {out : Raise.Done F}

def receive (Y : Sheet F) (out : Raise.Done F) :=
  dispatch Y (out.1,out.2.1)

def profile (Y : Sheet F) (out : Raise.Done F) : Labeled F :=
  (copy (receive Y out),out.2.2)

def repaired (Y : Sheet F) (out : Raise.Done F) :=
  refolded (copy (receive Y out)) out.2.2.1

def result (Y : Sheet F) (out : Raise.Done F) :=
  attach Y.2.1.1.1 (repaired Y out)

structure Posted (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (l : Answer) (Y : Sheet F) (out : Raise.Done F)
    (n d : ℕ) : Prop where
  valid : Rebuilt A w L J S l (repaired Y out)
  rank : Restitch.Numbered (repaired Y out).1 (repaired Y out).1.width (serial (receive Y out))
  sound : Runs.Short.Sound (profile Y out).1.1 (profile Y out).2.1 (profile Y out).2.2
  rows : (repaired Y out).1.rows ≤ d
  size : (repaired Y out).1.width ≤ n
  count : (repaired Y out).1.count ≤ 10*n
  pages : out.2.2.1.1 ≤ 6*d

theorem Position.reserved (b : Position Y₀ B₀ a) (h : Splice.Sound n out.2) :
    Reserved (copy (receive Y₀ out)).1 := by
  obtain ⟨f₀,t,_⟩ := b.seat
  obtain ⟨f,u,_⟩ := t.inside out.1.1.2.1
  intro i v
  let j : Fin ((sent Y₀).1.width out.1.1.2.1) := ⟨i,v⟩
  let X := (copy (receive Y₀ out)).1
  have l : X.label i = (f j).val := u.label j
  change X.label i < out.2.1.2.1.1 ∧ X.pos (X.label i) = i
  rw [l,h.width]
  exact ⟨(f j).isLt,u.pos j⟩

/-! Use the updated order and the clipped run table in the fast refill, including stable numbering. -/
theorem Position.post [NeZero n] (b : Position Y₀ B₀ a)
    (u : Raise.Finished B₀ a A c L J l out) (k : Glue.Ranked n out.1 out.2.1) :
    Posted A (B₀.newCost p c) L J S l Y₀ out n B₀.rows := by
  let d := receive Y₀ out
  obtain ⟨f,t,g,y⟩ := b.seat
  have loc : Locates d.1 a f := t
  have lit (j : ↥S) : d.2.1.1.2.1 (a.unit j).val = true :=
    (congrFun u.tint _).trans (b.lit j)
  have gray (j : ↥S) : d.2.1.1.2.1 (f (.inr j,true)).val = g :=
    (congrFun u.tint _).trans (y j)
  obtain ⟨β,q,h⟩ := u.archive
  have z := loc.rebuild (z:=d) lit ⟨g,gray⟩ u.holds h u.twins
  have w := loc.ranked (z:=d) lit ⟨g,gray⟩ h k
  have div : Divided (copy d).1 out.2.2.1 := u.sound.blocks
  refine ⟨Rebuilt.refold (U:=copy d) z.1 div,
    refolded_numbered (U:=copy d) (S₀:=out.2.2.1) w,
    ⟨?_,b.reserved u.sound,u.sound.tracks⟩,z.2.1,z.2.2.1,u.count,u.pages⟩
  obtain ⟨_,_,_,_,_,_,_,a⟩ := z.1
  exact a.admissible div

theorem Entered.post [NeZero n] (b : Entered Y₀ B₀ a A c L J V l)
    (issuer : Issuer F) (g : Solves solver) :
    Posted A (B₀.newCost p c) L J S l Y₀ (B₀.done solver) n B₀.rows := by
  obtain ⟨_,_,t,y⟩ := b.marked
  exact b.point.post (t.finished issuer g) (Glue.ranked t issuer g y b.first)

end NR53.Branched.Rescan.Renew.Feed
