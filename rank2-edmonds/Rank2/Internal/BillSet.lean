import Rank2.Online.Address
import Rank2.Internal.DeltaMask

/-! Boolean set operations for the roster. Mark the two lists in
fresh tables. A single sweep emits the answer without extra searches. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Round.Book
open Large Large.Flow Internal
variable {m w : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {W : Wire} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : W K} {e : I} {E : Finset I}

abbrev Mask (I : Type) := Table I Flag

def bits (E : Finset I) : I → Bool := fun e => decide (e ∈ E)

def paint : List I → Code W (Mask I)
  | [] => .tab fun _ => .flag false
  | e::r => .write (paint r) (.addr e) (.flag true)

theorem paint_ok (g : Gauge K) (x : W K) (r : List I) :
    Cost g (paint r) x (bits r.toFinset) (3*Fintype.card I+3*r.length) 0 := by
  induction r with
  | nil =>
    have h := Cost.table (fun _ : I => Cost.flag g x false)
    have hu : bits (([] : List I).toFinset) = fun _ => false := by
      ext; simp [bits]
    rw [hu]
    exact h.weaken (by simp; omega) le_rfl
  | cons e r ih =>
    have hu : bits (e::r).toFinset = Function.update (bits r.toFinset) e true := by
      funext j
      by_cases h : j = e
      · simp [h,bits]
      simp [bits,h]
    rw [hu,List.length_cons]
    exact (ih.set (Cost.addr g x e) (Cost.flag g x true)).weaken (by omega) le_rfl

def mask [Online.Address I] (E : Finset I) : Code W (Mask I) := paint (Online.ordered E)

theorem mask_ok [Online.Address I] (g : Gauge K) (x : W K) (E : Finset I) :
    Cost g (mask E) x (bits E) (6*Fintype.card I) 0 := by
  have hp := paint_ok g x (Online.ordered E)
  rw [Online.ordered_toFinset,Online.length_ordered] at hp
  have hh := E.card_le_univ
  exact hp.weaken (by omega) le_rfl

theorem read_ok {p : Code W (Mask I)} (hp : Cost g p x (bits E) 0 0) (e : I) :
    Tests g (.atIdx p e) x (e ∈ E) 2 0 :=
  Tests.make (hp.get e) (by simp [bits])

def sweep (p : I → Code W Flag) : List I → Flow W W (Finset I)
  | [] => ret ∅
  | i::r =>
    let v := sweep p r
    test (p i) (v.map (insert i)) v

omit [Fintype I] in
theorem sweep_ok {p : I → Code W Flag} (hp : ∀ e, Tests g (p e) x (e ∈ E) w 0) (r : List I) :
    Holds (sweep p r) (height g) x x (r.toFinset ∩ E) ((w+1)*r.length) 0 := by
  induction r with
  | nil =>
    rw [List.toFinset_nil,Finset.empty_inter]
    exact (ret_spec ..).weaken (Nat.zero_le _) le_rfl
  | cons e r ih =>
    rw [sweep,List.toFinset_cons,List.length_cons,Nat.mul_succ]
    by_cases he : e ∈ E
    · rw [Finset.insert_inter_of_mem he]
      exact (test_yes ((hp e).flag true (by simp [he])).run (ih.map (insert e))).weaken
        (by omega) le_rfl
    rw [Finset.insert_inter_of_notMem he]
    exact (test_no ((hp e).flag false (by simp [he])).run ih).weaken (by omega) le_rfl

abbrev Two (I : Type) := Both (Mask I) (Mask I)

def combine (erase : Bool) (e : I) : Code (Two I) Flag :=
  if erase then Frag.both (.atIdx .fst e) (Frag.opposite (.atIdx .snd e))
  else Frag.either (.atIdx .fst e) (.atIdx .snd e)

def merge [Online.Address I] (erase : Bool) (U V : Finset I) : Flow W W (Finset I) :=
  (sweep (combine erase) (Online.ordered Finset.univ)).runOn (.pair (mask U) (mask V))

theorem merge_ok [Online.Address I] (g : Gauge K) (x : W K) (erase : Bool) (U V : Finset I) :
    Holds (merge erase U V) (height g) x x (if erase then U \ V else U ∪ V)
      (21*Fintype.card I) 0 := by
  let a : Two I K := (bits U,bits V)
  have h₁ : Cost g (.fst : Code (Two I) (Mask I)) a (bits U) 0 0 :=
    Cost.fst (B:=Mask I) (D:=Mask I) (fun _ => trivial) _
  have h₂ : Cost g (.snd : Code (Two I) (Mask I)) a (bits V) 0 0 :=
    Cost.snd (A:=Mask I) (B:=Mask I) _ (fun _ => trivial)
  have ht : ∀ e, Tests g (combine erase e) a (e ∈ (if erase then U \ V else U ∪ V)) 8 0 := by
    intro e
    cases erase
    · exact (((read_ok h₁ e).either (read_ok h₂ e)).iff Finset.mem_union.symm).weaken
        (by decide) le_rfl
    exact ((read_ok h₁ e).both (read_ok h₂ e).opposite).iff Finset.mem_sdiff.symm
  have hs := sweep_ok ht (Online.ordered Finset.univ)
  rw [Online.ordered_toFinset,Finset.univ_inter,Online.length_ordered,Finset.card_univ] at hs
  exact (hs.runOn ((mask_ok g x U).pair (mask_ok g x V)).run).weaken (by omega) le_rfl

end Rank2.Local.Round.Book
