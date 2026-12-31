import Rank2.Internal.Process
import Rank2.Internal.Combine

/-! Highest-priority vertex of a mask, with a failure flag if the
mask is empty. This operation is used once per state transition. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc
open Frag

abbrev Clock (m : ℕ) := Table (Fin m) Index
abbrev Scores (m : ℕ) := Both (Clock m) (Mask m)
abbrev Best (m : ℕ) := Both Flag (AddrV m)

variable {m k : ℕ} {r : Fin m → ℕ} {S : Set (Fin m)} {o x : Fin m} {b : Bool}
    {K : Type} [Field K] [DecidableEq K] {g : Gauge K}

def Chosen (r : Fin m → ℕ) (S : Set (Fin m)) (b : Bool) (x : Fin m) :=
  (b = true → Highest r S x) ∧ (b = false → S = ∅)

def early (S : Set (Fin m)) (k : ℕ) := {i ∈ S | i.val < k}

def compare (i : Fin m) : Code (Both (Scores m) (Best m)) Flag :=
  let r : Code (Both (Scores m) (Best m)) (Clock m) := .seq .fst .fst
  both (.atIdx (.seq .fst .snd) i)
    (either (opposite (.seq .snd .fst))
      (.le (.read r (.seq .snd .snd)) (r.atIdx i)))

theorem compare_ok (g : Gauge K) (r : Fin m → ℕ) (S : Set (Fin m))
    (i x : Fin m) (b : Bool) :
    Tests g (compare i) ((r,included S),b,x)
      (i ∈ S ∧ (b ≠ true ∨ r x ≤ r i)) 13 0 := by
  have h := Peek.fst (A := Scores m) (B := Best m) g (r,included S) (b,x)
  have h' := Peek.snd (A := Scores m) (B := Best m) g (r,included S) (b,x)
  have hr := h.left.cost (h := 0) (fun _ => trivial)
  have hb := Tests.make (h'.left.cost (h := 0) trivial) (show b = true ↔ b = true from Iff.rfl)
  have hv := (hr.read (h'.right.cost (h := 0) trivial)).le (hr.get i)
  exact ((at_mask (h.right.cost (low_mask g S)) i).both (hb.opposite.either hv)).weaken
    (by decide) le_rfl

def better (i : Fin m) : Code (Both (Scores m) (Best m)) (Best m) :=
  .cond (compare i) (.pair (.flag true) (.addr i)) .snd

theorem better_ok (g : Gauge K) (i : Fin m)
    (hb : Chosen r (early S i.val) b x) :
    ∃ b' x', Chosen r (early S (i.val+1)) b' x' ∧
      Cost g (better i) ((r,included S),b,x) (b',x') 16 0 := by
  have ht := compare_ok g r S i x b
  have he (j : Fin m) : j ∈ early S (i.val+1) ↔ (j = i ∧ i ∈ S) ∨ j ∈ early S i.val := by
    simp only [early,Set.mem_ofPred_eq]
    by_cases hj : j = i
    · subst j; simp
    have hn : j.val ≠ i.val := fun h' => hj (Fin.ext h')
    simp [hj,show j.val < i.val+1 ↔ j.val < i.val by omega]
  by_cases hc : i ∈ S ∧ (b ≠ true ∨ r x ≤ r i)
  · refine ⟨true,i,⟨fun _ => ⟨(he i).mpr (.inl ⟨rfl,hc.1⟩),?_⟩,by simp⟩,?_⟩
    · intro j hj
      rcases (he _).mp hj with ⟨rfl,_⟩|hm
      · exact le_rfl
      cases b
      · rw [hb.2 rfl] at hm; exact False.elim hm
      · exact ((hb.1 rfl).2 _ hm).trans (hc.2.resolve_left (not_not.mpr rfl))
    · have hf := Cost.flag g (A := Both (Scores m) (Best m)) ((r,included S),b,x) true
      have ha := Cost.addr g (A := Both (Scores m) (Best m)) ((r,included S),b,x) i
      exact ht.pos hc (hf.pair ha)
  have hd := Cost.snd (A := Scores m) (B := Best m) (g := g) (h := 0)
    (x := (r,included S)) (y := (b,x)) ⟨trivial,trivial⟩
  refine ⟨b,x,⟨?_,?_⟩,ht.neg hc (hd.weaken (W := 2) (by decide) le_rfl)⟩
  · intro hb'
    have hh := hb.1 hb'
    refine ⟨(he _).mpr (.inr hh.1),?_⟩
    intro j hj
    rcases (he _).mp hj with ⟨rfl,hi⟩|hm
    · exact le_of_not_ge (fun h => hc ⟨hi,.inr h⟩)
    · exact hh.2 _ hm
  · intro hb'
    apply Set.eq_empty_of_forall_notMem
    intro j hj
    rcases (he _).mp hj with ⟨rfl,hi⟩|hm
    · exact hc ⟨hi,.inl (by simp [hb'])⟩
    · rw [hb.2 hb'] at hm; exact hm

def best (o : Fin m) : (k : ℕ) → k ≤ m → Code (Scores m) (Best m)
  | 0,_ => .pair (.flag false) (.addr o)
  | k+1,h => .keep (best o k (by omega)) (better ⟨k,h⟩)

theorem best_ok (g : Gauge K) (r : Fin m → ℕ) (S : Set (Fin m))
    (o : Fin m) (k : ℕ) (hk : k ≤ m) :
    ∃ b x, Chosen r (early S k) b x ∧
      Cost g (best o k hk) (r,included S) (b,x) (2+16*k) 0 := by
  induction k with
  | zero =>
    have hf := Cost.flag g (A := Scores m) (r,included S) false
    have ha := Cost.addr g (A := Scores m) (r,included S) o
    rw [best]
    exact ⟨false,o,by simp [Chosen,early],hf.pair ha⟩
  | succ k ih =>
    obtain ⟨b,x,hb,hc⟩ := ih (by omega)
    obtain ⟨b',x',hb',hc'⟩ := better_ok g ⟨k,hk⟩ hb
    rw [best]
    exact ⟨b',x',hb',(hc.keep hc').weaken (by omega) le_rfl⟩

theorem choose_ok (g : Gauge K) (r : Fin m → ℕ) (S : Set (Fin m)) (o : Fin m) :
    ∃ b x, Chosen r S b x ∧
      Cost g (best o m le_rfl) (r,included S) (b,x) (2+16*m) 0 := by
  have hh := best_ok g r S o m le_rfl
  have he : early S m = S := by ext; simp [early]
  rwa [he] at hh

end Rank2.Internal.Cut.Scc

