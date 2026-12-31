import Rank2.Large.Order
import Rank2.Large.FlowArray
import Rank2.Large.Candidate

/-! Constructing the neighbourhood and colour masks of all active
labels. Each admitted neighbour is written once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Finset Run

namespace Look
open Matrix Code Rank2.Large.Dense Flow
variable {X T C U K : Type} [Field K] [DecidableEq K]
  [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype T] [Online.Address T] [Fintype U] [Online.Address U] [Fintype C] [Online.Address C] [DecidableEq X] [DecidableEq U] [DecidableEq C]
  {l b : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
  {Y : C × Bool → Matrix U T K} {g : Gauge K} {x y : X} {t : U × U → ℕ}

def includeAnswer (r : Option X) (D : Finset X) :=
  match r with
  | none => D
  | some i => insert i D

omit [Fintype X] [Fintype C] [Fintype U] [Fintype T] [DecidableEq C]
     [DecidableEq K] in
omit [Online.Address X] [Online.Numbered X] [Online.Address T] [Online.Address U] [Online.Address C] in
theorem include_iff (h : Identifies k M S Y) {c : C} {r : Option X}
    (hr : Hit (Found M S Y x c) r) (D : Finset X) :
    y ∈ includeAnswer r D ↔ Found M S Y x c y ∨ y ∈ D := by
  cases r with
  | none => exact (or_iff_right (hr y)).symm
  | some i =>
    have hi : Found M S Y x c i := hr
    rw [includeAnswer,mem_insert]
    refine or_congr ?_ Iff.rfl
    constructor
    · rintro rfl; exact hi
    · intro hy
      exact h.unique hy.1.1 hi.1.1 (hy.2.symm.trans hi.2) (hy.1.2.trans hi.1.2.symm)

/- Check the actual list of previously admitted labels before writing a
new address. The negative branch can prepend it, with no further search. -/
def same {A : Wire} (i j : X) : Code A Flag :=
  let a := Online.Numbered.serial (some i)
  let b := Online.Numbered.serial (some j)
  Tests.both (.le (.number a) (.number b)) (.le (.number b) (.number a))

omit [DecidableEq X] [Online.Address X] [Fintype X] in
theorem same_ok (i j : X) {A : Wire} (h : K → ℕ) (a : A K) :
    Tests (same i j) h a (i = j) 8 0 := by
  let v := Online.Numbered.serial (some i)
  let w := Online.Numbered.serial (some j)
  apply ((Tests.num v w h a).and (Tests.num w v h a)).iff
  constructor
  · rintro ⟨h₁,h₂⟩
    have hh := congrArg (Online.Numbered.name X) (le_antisymm h₁ h₂)
    simpa only [v,w,Online.Numbered.name_serial,Option.some.injEq] using hh
  · rintro rfl; exact ⟨le_rfl,le_rfl⟩

def admit {A : Wire} (r : Option X) (D : Finset X) : Flow A A (Finset X) :=
  match r with
  | none => .ret D
  | some i => Flow.test (anyAllL (same i) (Online.ordered D)) (.ret D)
      (note (.addr i) (insert i D))

omit [DecidableEq C] [Online.Address C] in
theorem admit_ok (r : Option X) {D : Finset X} (hd : D.card ≤ Fintype.card C)
    {A : Wire} (h : K → ℕ) (a : A K) :
    Holds (admit r D) h a a (includeAnswer r D) (Fintype.card C*10+3) 0 := by
  cases r with
  | none => exact (ret_spec D h a).weaken (Nat.zero_le _) le_rfl
  | some i =>
    rw [admit,includeAnswer]
    have hm := anyAllL_spec (fun j => same_ok i j h a) (Online.ordered D)
    rw [Online.length_ordered] at hm
    have hi := hm.iff (show (∃ j ∈ (Online.ordered D), i = j) ↔ i ∈ D by simp)
    by_cases he : i ∈ D
    · rw [insert_eq_of_mem he]
      exact (test_yes (q := note (.addr i) D) (hi.yes he) (ret_spec D h a)).weaken (by omega) le_rfl
    · have hw : Meets ((Code.addr i : Code A _).run h a) i 1 0 := ⟨rfl,le_rfl,le_rfl⟩
      exact (test_no (p := ret D) (hi.no he) (note_spec hw (insert i D))).weaken (by omega) le_rfl

def neighbors (k : Keys X U l) (M : Marking X T C) (x : X) :
    List C → Flow (Board C U T X) (Board C U T X) (Finset X)
  | [] => .ret ∅
  | c::l => (ask k M x c).bind fun a => (neighbors k M x l).bind fun D =>
    admit a D

omit [Online.Address T] in
theorem neighbors_ok (hy : ∀ i, Small g b (Y i)) (h : Identifies k M S Y)
    (ht : k.Ready t) (hx : x ∈ S) (z : List C) :
    ∃ D : Finset X, (∀ y, y ∈ D ↔ (y ∈ S ∧ M.colour y ∈ z) ∧ Collinear M Y x y) ∧
      Holds (neighbors k M x z) (height g) ((lift Y,t),PutMask.bits S) ((lift Y,t),PutMask.bits S) D
        (z.length*(charge C U + (Fintype.card C*10+3))) (high b) := by
  induction z with
  | nil =>
    refine ⟨∅,by simp,?_⟩
    rw [neighbors]
    exact Holds.weaken (ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons c z ih =>
    obtain ⟨r,hr,hw⟩ := ask_ok hy h ht hx c
    obtain ⟨D,hD,ht⟩ := ih
    have hd : D.card ≤ Fintype.card C := by
      rw [← card_univ]
      apply card_le_card_of_injOn M.colour (fun _ _ => mem_univ _)
      intro i h₁ j h₂ hc
      obtain ⟨⟨hi,_⟩,he⟩ := (hD i).mp h₁
      obtain ⟨⟨hj,_⟩,he'⟩ := (hD j).mp h₂
      exact h.unique hi hj (he.symm.trans he') hc
    rw [neighbors,List.length_cons,Nat.succ_mul]
    have hm := admit_ok (A := Board C U T X) r hd (height g) ((lift Y,t),PutMask.bits S)
    have he := hw.bind (f := fun r => (neighbors k M x z).bind (admit r))
      (ht.bind (f := admit r) hm)
    refine ⟨includeAnswer r D,?_,he.weaken (by omega) (by omega)⟩
    intro y
    rw [include_iff h hr,hD,List.mem_cons,Found,and_or_left,or_and_right]

def one (k : Keys X U l) (M : Marking X T C) (x : X) :
    Flow (Board C U T X) (Board C U T X) (Finset X) :=
  Flow.test (.atIdx .snd x) (neighbors k M x (Online.ordered univ)) (.ret ∅)

def listings (k : Keys X U l) (M : Marking X T C) (S : Finset X) :
    Flow (Screen C U T) (Screen C U T) (X → Finset X) :=
  (everyAll (one k M) (fun _ => ∅)).runOn (.pair (.pair .arg k.directory) (PutMask.buildSet S))

def cost (X C U : Type) [Fintype X] [Fintype C] [Fintype U] :=
  Keys.cost X U + Fintype.card X*6 + Fintype.card X*(Fintype.card C*(charge C U+(Fintype.card C*10+3))+4)

def Exact (M : Marking X T C) (S : Finset X) (Y : C × Bool → Matrix U T K)
    (x : X) (D : Finset X) := ∀ y, y ∈ D ↔ x ∈ S ∧ y ∈ S ∧ Collinear M Y x y

omit [Online.Address T] in
theorem one_ok (hy : ∀ i, Small g b (Y i)) (h : Identifies k M S Y) (ht : k.Ready t) (x : X) :
    ∃ D, Exact M S Y x D ∧ Holds (one k M x) (height g) ((lift Y,t),PutMask.bits S) ((lift Y,t),PutMask.bits S) D
      (Fintype.card C*(charge C U+(Fintype.card C*10+3))+3) (high b) := by
  have hf := membership Y t S x (height g)
  by_cases hx : x ∈ S
  · obtain ⟨D,he,hw⟩ := neighbors_ok hy h ht hx (Online.ordered univ)
    rw [Online.length_ordered,card_univ] at hw
    exact ⟨D,by simpa [Exact,hx] using he,
      Holds.weaken (test_yes (hf.yes hx) hw) (by omega) (by omega)⟩
  · exact ⟨∅,by simp [Exact,hx],Holds.weaken
      (test_no (hf.no hx) (ret_spec _ _ _)) (by omega) (Nat.zero_le _)⟩

omit [Online.Address T] in
theorem listings_ok (hy : ∀ i, Small g b (Y i)) (h : Identifies k M S Y) :
    ∃ r, (∀ i, Exact M S Y i (r i)) ∧ Holds (listings k M S)
      (height g) (lift Y) (lift Y) r (cost X C U) (high b) := by
  obtain ⟨t,ht,he⟩ := k.directory_ok (height g) (W := Screen C U T) (lift Y)
  obtain ⟨r,hr,hs⟩ := everyAll_spec (one_ok hy h ht) (fun _ => ∅)
  have hh : Meets ((Code.arg : Code (Screen C U T) _).run (height g) (lift Y))
      (lift Y) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hu := hs.runOn (Code.pair_meets (Code.pair_meets hh he) (PutMask.buildSet_ok S (height g) (W := Screen C U T) (lift Y)))
  simp only [zero_add,zero_max] at hu
  exact ⟨r,hr,hu⟩

end Look
end Rank2.Large
