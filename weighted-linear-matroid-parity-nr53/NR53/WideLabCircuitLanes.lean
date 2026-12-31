import NR53.WideLabCircuitAddresses

/-! Old labels are used throughout both insertion sweeps, even when several visible axes have since been deleted. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}
open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}
variable {d : Desk F} {w₀ : J → Desk F}
variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}
open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}

section

namespace Desk
variable (d : Desk F)

def anchored (i : ℕ) := d.marked i && decide (d.item i = i)
def stop (o : Bool) (i : ℕ) :=
  decide (i < d.width) && (if o then d.home i else d.anchored i)

def reservedAt (o : Bool) (i : ℕ) :=
  let t := offset o d.width
  decide (t ≤ i) && decide (i < t+d.width) && d.anchored (i-t)

def oldPlace (o : Bool) (i : ℕ) :=
  let j := i - offset o d.width
  if d.reservedAt o i then if o then d.now j else j else i

def shift (o : Bool) (b : Flip.Board F) : Shift F :=
  (b,tab false (span d.width) (d.stop o),tab 0 (span d.width) (d.oldPlace o))

end Desk

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem anchor (i : Fin n) : d.anchored i.val = true ↔ ∃ g, B.axis g = i := by
  rw [Desk.anchored,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨c,f⟩
    obtain ⟨g,v⟩ := (h₀.applies _).mp c
    exact ⟨g,Fin.ext ((h₀.owned g i v).symm.trans f)⟩
  rintro ⟨g,rfl⟩
  exact ⟨h₀.yes (B.mem g),h₀.owned _ _ (B.mem g)⟩

theorem selected (o : Bool) (i : Fin n) :
    (if o then d.home i.val else d.anchored i.val) = true ↔ ∃ g, seat B D o g = i := by
  cases o
  · exact h₀.anchor i
  have v := h₀.root_at i
  change tab false d.width d.home i.val = true ↔ _ at v
  rw [tab_in _ _ (i.isLt.trans_eq h₀.width.symm)] at v
  exact v

theorem stopping (o : Bool) (i : Fin (span n)) : d.stop o i.val = retire B D o i := by
  apply Bool.eq_iff_iff.mpr
  rw [Desk.stop,Bool.and_eq_true,decide_eq_true_eq,h₀.width,retire,decide_eq_true_eq]
  constructor
  · rintro ⟨c,f⟩
    obtain ⟨g,q⟩ := (h₀.selected o ⟨_,c⟩).mp f
    exact ⟨g,Fin.ext (congrArg (fun i : Fin n => i.val) q)⟩
  rintro ⟨g,rfl⟩
  exact ⟨(seat B D o g).isLt,(h₀.selected o _).mpr ⟨g,rfl⟩⟩

end Closing

end

/-! Every marked position copies precisely its own pivot and every other non-vacated position uses the identity. -/
namespace Closing
variable (h₀ : Closing d e B D k σ H)

include h₀

theorem reserved (o : Bool) (i : Fin (span n)) :
    d.reservedAt o i.val = true ↔ i ∈ Set.range (B.fresh o) := by
  simp only [Desk.reservedAt,h₀.width,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,f⟩
    obtain ⟨g,t⟩ := (h₀.anchor ⟨_,show i.val - offset o n < n by omega⟩).mp f
    have y : (B.axis g).val = i.val - offset o n := congrArg Fin.val t
    refine ⟨g,Fin.ext ?_⟩
    change offset o n + (B.axis g).val = i.val
    omega
  rintro ⟨g,rfl⟩
  change ((offset o n ≤ offset o n + (B.axis g).val) ∧
      (offset o n + (B.axis g).val < offset o n + n)) ∧
      d.anchored (offset o n + (B.axis g).val - offset o n) = true
  rw [Nat.add_sub_cancel_left]
  exact ⟨⟨by omega,by omega⟩,(h₀.anchor _).mpr ⟨g,rfl⟩⟩

theorem address (o : Bool) (i : Fin (span n)) : d.oldPlace o i.val = (sendTo B D o i).val := by
  by_cases h : i ∈ Set.range (B.fresh o)
  · obtain ⟨g,rfl⟩ := h
    simp only [Desk.oldPlace,(h₀.reserved o _).mpr ⟨g,rfl⟩,ite_true,
      (placed B D o).earlier,h₀.width]
    have t : (B.fresh o g).val = offset o n + (B.axis g).val := rfl
    rw [t,Nat.add_sub_cancel_left,h₀.addr (B.mem g)]
    cases o <;> rfl
  simp only [Desk.oldPlace,h₀.reserved,h,ite_false,(placed B D o).unmarked i h]

theorem wired (o : Bool) (b : Flip.Board F) :
    (d.shift o b).ready (retire B D o) (sendTo B D o) := by
  have f (i : Fin (span n)) : i.val < span d.width := h₀.width.symm ▸ i.isLt
  exact ⟨fun i => (tab_in _ _ (f i)).trans (h₀.stopping o i),
    fun i => (tab_in _ _ (f i)).trans (h₀.address o i)⟩

end Closing

/-! Compute all source and retirement addresses without a scan over the cut family at an individual position. -/
namespace Desk
variable {a : X → Desk F} {i : X → ℕ}

theorem fixed_span (w : Fixed F a) : Fixed F (fun y => span (a y).width) := by
  let r := fixed_width w
  exact (r.inc r).inc r

theorem fixed_offset (o : Bool) (w : Fixed F a) : Fixed F (fun y => offset o (a y).width) :=
  (Fixed.bit o).branch (fixed_width w) ((fixed_width w).inc (fixed_width w))

theorem fixed_anchor (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).anchored (i y)) :=
  (fixed_marked w k).both ((fixed_item w k).eq k)

theorem fixed_stop (o : Bool) (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).stop o (i y)) :=
  (k.lt (fixed_width w)).both ((Fixed.bit o).branch (fixed_home w k) (fixed_anchor w k))

theorem fixed_reserved (o : Bool) (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).reservedAt o (i y)) := by
  let v := fixed_offset o w
  exact ((v.atMost k).both (k.lt (v.inc (fixed_width w)))).both (fixed_anchor w (k.dec v))

theorem fixed_place (o : Bool) (w : Fixed F a) (k : Fixed F i) :
    Fixed F (fun y => (a y).oldPlace o (i y)) := by
  let j := k.dec (fixed_offset o w)
  exact (fixed_reserved o w k).branch ((Fixed.bit o).branch (fixed_now w j) j) k

theorem pay_shift (o : Bool) (a : J → Desk F × Flip.Board F) (b : Budget T)
    (q : ∀ i, (span (a i).1.width:ℝ) ≤ T i) :
    Paid F a (fun i => (a i).1.shift o (a i).2) T := by
  let t := Fixed.var (F:=F) (X:=Desk F × Flip.Board F)
  let r := Fixed.var (F:=F) (X:=(Desk F × Flip.Board F) × ℕ)
  exact (t.snd.paid a b).pair (((fixed_span t.fst).payTab (.bit false)
    (fixed_stop o r.fst.fst r.snd) a b q).pair
      ((fixed_span t.fst).payTab (.num 0) (fixed_place o r.fst.fst r.snd) a b q))

end Desk

/-! The insertion sweeps run over all cuts at once. Their row count grows only with the number of cuts. -/
section

def marker (B : Base V n) (D : V → Act F n) (o : Bool) (l : List V) :=
  Circuit.Part.series (fun g => Circuit.moving F (position B D o g) (B.fresh o g)) l

def adjusted (B : Base V n) (D : V → Act F n) (o : Bool) :=
  stepColor (retire B D o) (sendTo B D o)

namespace Closing
variable (h₀ : Closing d e B D k σ H)
include h₀

theorem seat_mem (o : Bool) (g : V) : seat B D o g ∈ B.area g := by
  cases o
  · exact B.mem g
  exact h₀.mem g

theorem insertion (o : Bool) (a : l₀.Nodup) (b : l₀.toFinset = univ) :
    Wiring (position B D o) (B.fresh o) (marker B D o l₀) := by
  refine wiring _ _ (B.sockets.cells_separate B.apart)
    (fun g => (B.sockets.plain ..).mpr (h₀.seat_mem o g)) ?_
    (fun g r => disjoint_slots o (B.axis g) ⟨seat B D o g,r⟩)
    a (fun i => List.mem_toFinset.mp (by rw [b];exact mem_univ _))
  intro g
  cases o
  · exact (B.sockets.at_source ..).mpr rfl
  exact (B.sockets.at_destination ..).mpr rfl

theorem inserted (o : Bool) (a : l₀.Nodup) (b : l₀.toFinset = univ)
    {R : Form F (Fin (span n) → F)} {side : Fin (span n) → Bool}
    (v : Flip.Encodes board (physical R) side) :
    Flip.Encodes (d.shift o board).result (physical ((marker B D o l₀).add R))
      (adjusted B D o side) :=
  (h₀.wired o board).done v (h₀.insertion o a b) (placed ..)

theorem growth (o : Bool) (a : l₀.Nodup) (b : l₀.toFinset = univ)
    (side : Fin (span n) → Bool) :
    tally (adjusted B D o side) ≤ tally side + 2*Fintype.card V :=
  change_mass (h₀.insertion o a b) (placed ..) _

end Closing

end

end Ledger

end NR53.Wedge.Spin.Deferred
