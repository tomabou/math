import Rank2.Large.Ordinal
import Rank2.Large.PutMask
import Rank2.Online.Ordinal

/-! Deterministic indexed sweeps. They always read a whole generated list,
so a linear lower bound pays for generating the range even if the first
entry is a hit. The original guard budgets are unchanged. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Finset Run
open Online (Address ordered mem_ordered length_ordered nodup_ordered ordered_toFinset)
variable {A W : Wire} {I J K α : Type} [Field K] [DecidableEq K]
  {h : K → ℕ} {x : W K} {p : I → Code W Flag} {P : I → Prop} {w H : ℕ}

namespace Flow

def seekAll (p : I → Code W Flag) : List I → Flow W W (Option I)
  | [] => ret none
  | i::l => (seekAll p l).bind fun a => test (p i) (ret (some i)) (ret a)

theorem seekAll_spec (hp : ∀ i, Tests (p i) h x (P i) w H) (l : List I) :
    ∃ r, Hit (fun i => i ∈ l ∧ P i) r ∧
      Holds (seekAll p l) h x x r (l.length * (w+1)) H := by
  induction l with
  | nil => exact ⟨none,fun _ hi => List.not_mem_nil hi.1,
      (ret_spec (none : Option I) h x).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons i l ih =>
    obtain ⟨a,ha,he⟩ := ih
    rw [seekAll,List.length_cons,Nat.succ_mul]
    by_cases hi : P i
    · refine ⟨some i,⟨List.mem_cons_self,hi⟩,?_⟩
      exact Holds.weaken (he.bind (test_yes ((hp i).yes hi) (ret_spec _ _ _))) (by omega) (by omega)
    refine ⟨a,?_,Holds.weaken (he.bind (test_no ((hp i).no hi) (ret_spec _ _ _)))
      (by omega) (by omega)⟩
    cases a with
    | none =>
      intro j hj
      rcases List.mem_cons.mp hj.1 with rfl|hu
      · exact hi hj.2
      exact ha _ ⟨hu,hj.2⟩
    | some j => exact ⟨List.mem_cons_of_mem _ ha.1,ha.2⟩

def scanAll [Fintype I] [Address I] (p : I → Code W Flag) :=
  seekAll p (ordered univ)

theorem scanAll_spec [Fintype I] [Address I] (hp : ∀ i, Tests (p i) h x (P i) w H) :
    ∃ r, Hit P r ∧ Holds (scanAll p) h x x r (Fintype.card I*(w+1)) H := by
  simpa only [scanAll,mem_ordered,mem_univ,true_and,length_ordered,card_univ] using
    seekAll_spec hp (ordered univ)

end Flow

def anyAllL (p : I → Code W Flag) : List I → Code W Flag
  | [] => .flag false
  | i::l => .keep (p i) (.cond (.seq .fst (anyAllL p l)) (.flag true) .snd)

theorem anyAllL_spec (hp : ∀ i, Tests (p i) h x (P i) w H) (l : List I) :
    Tests (anyAllL p l) h x (∃ i ∈ l, P i) (l.length*(w+2)+1) H := by
  induction l with
  | nil => exact ⟨false,by simp,⟨rfl,by simp [anyAllL,Code.run,step],Nat.zero_le _⟩⟩
  | cons i l ih =>
    simp only [List.length_cons,Nat.succ_mul,anyAllL,List.mem_cons,or_and_right,exists_or,
      exists_eq_left]
    obtain ⟨a,ha,hu⟩ := hp i
    obtain ⟨b,hb,hv⟩ := ih
    have ht := Code.seq_meets
      (show Meets ((Code.fst : Code (Both W Flag) _).run h (x,a)) x 0 0 from ⟨rfl,le_rfl,le_rfl⟩)
      hv
    cases b
    · refine ⟨a,by simp [← hb,ha],?_⟩
      exact (Code.keep_meets hu (Code.cond_meets (p:=.flag true) (q:=.snd) ht
        (y:=a) (w':=0) (b':=0) ⟨rfl,le_rfl,le_rfl⟩)).weaken (w':=l.length*(w+2)+(w+2)+1) (h':=H) (by omega) (by omega)
    · refine ⟨true,by simp [← hb],?_⟩
      exact (Code.keep_meets hu (Code.cond_meets (p:=.flag true) (q:=.snd) ht
        (y:=true) (w':=1) (b':=0) ⟨rfl,le_rfl,le_rfl⟩)).weaken (w':=l.length*(w+2)+(w+2)+1) (h':=H) (by omega) (by omega)

def anyAll [Fintype I] [Address I] (p : I → Code W Flag) := anyAllL p (ordered univ)

theorem anyAll_spec [Fintype I] [Address I] (hp : ∀ i, Tests (p i) h x (P i) w H) :
    Tests (anyAll p) h x (∃ i, P i) (Fintype.card I*(w+2)+1) H := by
  simpa only [anyAll,mem_ordered,mem_univ,true_and,length_ordered,card_univ] using
    anyAllL_spec hp (ordered univ)

def countAll [Fintype I] [Address I] (p : I → Code W Flag) : Code W Index :=
  tally p (ordered univ)

theorem countAll_meets [DecidableEq I] [Fintype I] [Address I] [DecidablePred P]
    (hp : ∀ i, Tests (p i) h x (P i) w H) :
    Meets ((countAll p).run h x) (univ.filter P).card (Fintype.card I*(w+3)+1) H := by
  have ht := tally_meets hp (ordered univ)
  rw [← List.sum_toFinset _ (nodup_ordered _),ordered_toFinset,
    length_ordered,card_univ,← card_filter] at ht
  exact ht


namespace Flow
section Sets
variable [Address I] [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
def collectAll (p : I → Code W Flag) := gather p (ordered univ)

def orderedPart (S : Finset I) := (ordered univ).filter fun i => decide (i ∈ S)

theorem collectAll_spec {S : Finset I} (hp : ∀ i, Tests (p i) h x (i ∈ S) w H) :
    Holds (collectAll p) h x x (orderedPart S) (Fintype.card I*(w+2)) H := by
  simpa only [collectAll,orderedPart,length_ordered,card_univ] using gather_spec hp (ordered univ)

@[simp] theorem orderedPart_finset (S : Finset I) : (orderedPart S).toFinset = S := by
  ext; simp [orderedPart]

@[simp] theorem orderedPart_length (S : Finset I) : (orderedPart S).length = S.card := by
  have hh : (orderedPart S).Nodup := (nodup_ordered _).filter _
  simpa using (List.toFinset_card_of_nodup hh).symm

theorem orderedPart_nodup (S : Finset I) : (orderedPart S).Nodup := (nodup_ordered _).filter _

def everyAll (f : I → Flow A A α) (d : I → α) := array f d (ordered univ)

theorem everyAll_spec {f : I → Flow W W α} {P : I → α → Prop}
    (hf : ∀ i, ∃ a, P i a ∧ Holds (f i) h x x a w H) (d : I → α) :
    ∃ r, (∀ i, P i (r i)) ∧ Holds (everyAll f d) h x x r (Fintype.card I*(w+1)) H := by
  simpa only [everyAll,length_ordered,card_univ,mem_ordered,mem_univ,true_implies] using
    array_spec hf d (ordered univ)

end Sets

def readLabels (I : Type) [Fintype I] [Address I] [DecidableEq I] (u : ℕ) :
    Flow (Table I Index) (Table I Index) (I → ℕ) :=
  everyAll (fun i => (readBits u 0).runOn (.atIdx .arg i)) (fun _ => 0)

theorem readLabels_ok [Fintype I] [Address I] [DecidableEq I] {u N : ℕ} {a : I → ℕ}
    (h : K → ℕ) (ha : ∀ i, a i < 2^u) (hi : Fintype.card I ≤ N) :
    Holds (readLabels I u) h a a a (N*(u*3+3)) 0 := by
  have hw (i : I) : Meets ((Code.atIdx .arg i : Code (Table I Index) _).run h a) (a i) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  obtain ⟨t,ht,hm⟩ := everyAll_spec (P := fun i t => t = a i) (fun i =>
    ⟨a i,rfl,(readBits_ok h (Nat.zero_le _) (by rw [Nat.zero_add]; exact ha i)).runOn (hw i)⟩)
    (fun _ => 0)
  cases funext ht
  exact hm.weaken (Nat.mul_le_mul hi (by omega)) le_rfl

section Label
variable [Address J]

def matchKey (i j : J) : Code W Flag :=
  Tests.both (.le (.number (Address.key i)) (.number (Address.key j)))
    (.le (.number (Address.key j)) (.number (Address.key i)))

theorem matchKey_ok (i j : J) (h : K → ℕ) (x : W K) :
    Tests (matchKey i j) h x (i = j) 8 0 := by
  let a := Address.key i
  let b := Address.key j
  exact ((Tests.num a b h x).and (Tests.num b a h x)).iff
    (le_antisymm_iff.symm.trans Address.equal)

def findKey (j : J) (e : Finset J) : Flow W W (Option ↥e) :=
  scanAll (fun k => matchKey j k.val)

theorem findKey_exact (e : Finset J) (j : J) (hj : j ∈ e) (h : K → ℕ) (x : W K) :
    Holds (findKey j e) h x x (some ⟨j,hj⟩) (Fintype.card ↥e*9) 0 := by
  obtain ⟨t,ht,hm⟩ := scanAll_spec (fun k : e => matchKey_ok j k.val h x)
  cases t with
  | none => exact (ht ⟨j,hj⟩ rfl).elim
  | some i =>
    have hi : (⟨j,hj⟩ : e) = i := Subtype.ext ht
    rw [hi]
    exact hm

theorem findKey_ok [Fintype J] (e : Finset J) (j : J) (hj : j ∈ e) (h : K → ℕ) (x : W K) :
    Holds (findKey j e) h x x (some ⟨j,hj⟩) (Fintype.card J*9) 0 :=
  (findKey_exact e j hj h x).weaken (Nat.mul_le_mul_right _ ((Fintype.card_coe e).le.trans
    (Finset.card_le_univ _))) le_rfl

end Label
end Flow
namespace PutMask
open Flow

variable [Fintype I] [Address I] [DecidableEq I]

def buildSet (S : Finset I) : Code W (Map I) := writeAll (ordered S)

theorem buildSet_ok (S : Finset I) (h : K → ℕ) (x : W K) :
    Meets ((buildSet S).run h x) (bits S) (Fintype.card I*6) 0 := by
  have hh := writeAll_ok (ordered S) h x
  rw [length_ordered,ordered_toFinset] at hh
  exact hh.weaken (by have := card_le_univ S;omega) le_rfl

def extractSet (p : Code W (Map I)) : Flow W W (Finset I) :=
  (Flow.collectAll (p.atIdx)).map List.toFinset

theorem extractSet_ok {S : Finset I} {p : Code W (Map I)} (hp : Meets (p.run h x) (bits S) 0 0) :
    Holds (extractSet p) h x x S (Fintype.card I*4) 0 := by
  have hh := (Flow.collectAll_spec (read_ok hp)).map List.toFinset
  rw [orderedPart_finset] at hh
  exact hh

end PutMask
end Rank2.Large
