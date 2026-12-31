import Rank2.Large.Order
import Rank2.Large.Track

/-! Full regrouping cost. The whole old group is removed whenever an
address in it has become unavailable. Surviving groups are reconstructed
from the per-colour reports. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Zones
open Finset Run Flow Matrix

variable {X T C U I K : Type} [Field K] [DecidableEq K]
    [Fintype X] [Online.Address X] [Online.Numbered X] [Fintype C] [Online.Address C] [DecidableEq X] [DecidableEq U] [DecidableEq C]
    {l b : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
    {A Y : C × Bool → Matrix U T K} {F : C × Bool → Finset U}
    {p : Zones X} {g : Gauge K} {E : Wire}

variable [Fintype U] [Online.Address U]

abbrev Marks (X C U : Type) := Both (PutMask.Map X) (Table (C × Bool) (PutMask.Map U))

def mark (p : Zones X) (F : C × Bool → Finset U) : Code E (Marks X C U) :=
  .pair (PutMask.buildSet p.active) (.tab fun i => PutMask.buildSet (F i))

def prepared (p : Zones X) (F : C × Bool → Finset U) :=
  (PutMask.bits p.active, fun i => PutMask.bits (F i))

def price (X C U : Type) [Fintype X] [Fintype C] [Fintype U] :=
  Fintype.card X*6 + Fintype.card C*2*(Fintype.card U*6+2)

omit [DecidableEq C] [Online.Numbered X] [Online.Address C] in
theorem mark_ok (p : Zones X) (F : C × Bool → Finset U) (h : K → ℕ) (e : E K) :
    Meets ((p.mark F).run h e) (p.prepared F) (price X C U) 0 := by
  have ht := Code.tab_meets (fun i => PutMask.buildSet_ok (F i) h e)
  rw [Fintype.card_prod,Fintype.card_bool] at ht
  exact Code.pair_meets (PutMask.buildSet_ok p.active h e) ht

def unavailable (k : Keys X U l) (x : X) : Code (Marks X C U) Flag :=
  anyAll fun i : C × Bool => .atIdx (.atIdx .snd i) (k.key i.2 x)

def safe (p : Zones X) (k : Keys X U l) (x : X) : Code (Marks X C U) Flag :=
  Tests.both (.atIdx .fst x) (Tests.neg (anyAllL (unavailable k) (Online.ordered (p.group x))))

def scanWork (C : Type) [Fintype C] :=
  Fintype.card C*(Fintype.card C*2*6+3)+7

omit [DecidableEq C] [Online.Address X] [Online.Numbered X] [Online.Address U] in
theorem unavailable_ok (p : Zones X) (k : Keys X U l) (F : C × Bool → Finset U)
    (x : X) (h : K → ℕ) :
    Tests (unavailable k x) h (p.prepared F) (x ∈ k.suspects F)
      (Fintype.card C*2*6+1) 0 := by
  have hs (i : C × Bool) :
      Tests (.atIdx (.atIdx .snd i) (k.key i.2 x) : Code (Marks X C U) Flag)
        h (p.prepared F) (k.key i.2 x ∈ F i) 4 0 :=
    ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩
  have hh := anyAll_spec hs
  rw [Fintype.card_prod,Fintype.card_bool] at hh
  exact hh.iff (k.suspect_iff _ _).symm

omit [DecidableEq C] [Online.Numbered X] [Online.Address U] in
theorem safe_ok (hp : p.Valid (Fintype.card C)) (k : Keys X U l)
    (F : C × Bool → Finset U) (x : X) (h : K → ℕ) :
    Tests (p.safe k x) h (p.prepared F) (x ∈ p.liveSet k F) (scanWork C) 0 := by
  have hh := anyAllL_spec (fun i => unavailable_ok p k F i h) (Online.ordered (p.group x))
  rw [Online.length_ordered] at hh
  have hr : Meets ((Code.fst : Code (Marks X C U) _).run h (p.prepared F))
      (PutMask.bits p.active) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := (PutMask.read_ok hr x).and hh.not
  have hu := Nat.mul_le_mul_right (Fintype.card C*2*6+1+2) (hp.size x)
  exact (ht.iff (by simp [liveSet,clean,disjoint_left])).weaken
    (by
      have hv : (p.group x).card*(Fintype.card C*2*6+1+2) ≤
          Fintype.card C*(Fintype.card C*2*6+3) := hu
      unfold scanWork; omega) le_rfl

def chooseGroup (p : Zones X) (D : X → Finset X) (x : X) :
    Flow (PutMask.Map X) (PutMask.Map X) (Finset X) :=
  Flow.test (.atIdx .arg x) (.ret (D x)) (.ret (p.group x))

def reset (p : Zones X) (S : Finset X) (D : X → Finset X) : Flow E E (Zones X) :=
  ((Flow.everyAll (p.chooseGroup D) p.group).map (fun t => ⟨S,t⟩)).runOn (PutMask.buildSet S)

omit [Online.Numbered X] in
theorem reset_ok (p : Zones X) (S : Finset X) (D : X → Finset X) (h : K → ℕ) (e : E K) :
    Holds (p.reset S D) h e e
      ⟨S,fun x => if x ∈ S then D x else p.group x⟩ (Fintype.card X*10) 0 := by
  let r := fun x => if x ∈ S then D x else p.group x
  have hm (x : X) : Holds (p.chooseGroup D x) h (PutMask.bits S) (PutMask.bits S) (r x) 3 0 := by
    have hr : Meets ((Code.arg : Code (PutMask.Map X) _).run h (PutMask.bits S))
        (PutMask.bits S) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
    have hi := PutMask.read_ok hr x
    rw [chooseGroup]
    by_cases he : x ∈ S
    · rw [show r x = D x from ite_eq_left he]
      exact test_yes (hi.yes he) (ret_spec _ _ _)
    · rw [show r x = p.group x from ite_eq_right he]
      exact test_no (hi.no he) (ret_spec _ _ _)
  obtain ⟨t,ht,hw⟩ := everyAll_spec (P := fun x z => z = r x)
    (fun x => ⟨_,rfl,hm x⟩) p.group
  rw [funext ht] at hw
  exact ((hw.map (Zones.mk S)).runOn (PutMask.buildSet_ok S h e)).weaken (by omega) le_rfl

variable [Fintype T] [Online.Address T] [Fintype I] [Online.Address I] {L : Matrix I T K} {W : Finset T}

def update (p : Zones X) (k : Keys X U l) (M : Marking X T C) (F : C × Bool → Finset U) :
    Flow (Look.Screen C U T) (Look.Screen C U T) (Zones X) :=
  ((Flow.collectAll (p.safe k)).runOn (p.mark F)).bind fun z =>
    (Look.listings k M z.toFinset).bind (p.reset z.toFinset)

def work (X C U : Type) [Fintype X] [Fintype C] [Fintype U] :=
  price X C U + Fintype.card X*(scanWork C+2) + (Look.cost X C U + Fintype.card X*10)

omit [Online.Address T] [Online.Address I] in
theorem update_ok (h : Track p k M S F Y) (hi : Indexed k M S L A)
    (hw : Dense.State A Y F W) (hy : ∀ i, Small g b (Y i)) :
    ∃ q, Later p q ∧ Ready q k M S F Y ∧
      Holds (p.update k M F) (height g) (Dense.lift Y) (Dense.lift Y)
        q (work X C U) (Look.high b) := by
  have h₀ := (collectAll_spec (fun x => safe_ok h.valid k F x (height g))).runOn
    (mark_ok p F (height g) (E := Look.Screen C U T) (Dense.lift Y))
  obtain ⟨D,hd,hm⟩ := Look.listings_ok hy (h.identifies hi hw)
  obtain ⟨ht,hq⟩ := h.next hi hw hd
  refine ⟨_,ht,hq,?_⟩
  unfold update
  refine Holds.weaken (Holds.bind h₀ ?_) le_rfl (max_le (Nat.zero_le _) le_rfl)
  rw [orderedPart_finset]
  exact Holds.weaken (Holds.bind hm (reset_ok p (p.liveSet k F) D (height g) (Dense.lift Y)))
    le_rfl (by omega)

end Rank2.Large.Zones
