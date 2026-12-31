import Rank2.Online.Address
import Rank2.Forest.Secant
import Rank2.Forest.Label
import Rank2.Forest.Collapse

/-!
# Detecting all remote changes in one pass
A changed remote tree carries an explicit edge whose secant is nonzero.
No check that its current terminal table still has rank one is used.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Duo Charge
open scoped Classical

variable {m d w h : ℕ} {H J K T : Type} [Field K] {F : Atlas m H}
    {P Q : Palette m J T K} {c : J} {W : Support m} {i : H}

structure Standing (F : Atlas m H) (c : J) (P : Palette m J T K) : Prop where
  live : Live F.active (probe P c)
  edges : ∀ i, (F.tree i).Oriented P.C (probe P c)

theorem Standing.safe {e : Link m} (h : Standing F c P) (hf : Covers F)
    (he : e ∈ links (F.tree i)) : Safe e P.C (probe P c) :=
  Link.safe he (fun _ hj => h.live _ (hf.inside _ _ hj)) (h.edges i)

abbrev Report (m : ℕ) (H : Type) := H → Option (Choice m)

def Remote (F : Atlas m H) (W : Support m) (i : H) :=
  F.selected i = true ∧ Apart (F.set i) W

def Lists (F : Atlas m H) (W : Support m) (c : J) (P Q : Palette m J T K)
    (i : H) : Option (Choice m) → Prop
  | none => Remote F W i → Similar (F.tree i) P.C Q.C (probe P c) (probe Q c)
  | some (e,_) => Remote F W i ∧ e ∈ links (F.tree i) ∧ Secant.Distinct c e P Q

variable {A : Wire} {g : Gauge K} [DecidableEq K] {a : A K}
    {q r : Reader A (Key m J T)}

/-- Every member of the old tree has a flag for the currently moving
scope. A positive flag suffices to mark the tree as touched. -/
def overlap (S W : Support m) : Select A (Option (Fin m)) :=
  Flow.first (fun i => .flag (W i)) (Online.ordered (Finset.univ.filter fun i => S i))

theorem overlap_ok (g : Gauge K) (a : A K) (S W : Support m) :
    Selects g (overlap S W) a (fun z => z.isSome = true ↔ ¬Apart S W)
      (count S*2) 0 := by
  have h := Selects.first (g:=g) (a:=a) (h:=0) (w:=1) (F:=W)
    (q:=fun i => .flag (W i))
    (l:=(Online.ordered (Finset.univ.filter fun i => S i))) (fun _ _ => ⟨rfl,le_rfl,le_rfl⟩)
  rw [Online.length_ordered] at h
  refine h.change ?_
  rintro (_|k) he
  · have hs : Apart S W := fun i hi => he i (by simp [hi])
    simp [hs]
  have hn : ¬Apart S W := fun h => Bool.noConfusion <|
    he.2.symm.trans (h k (by simpa using he.1))
  simp [hn]

def inspect (F : Atlas m H) (W : Support m) (c : J) (q r : Reader A (Key m J T)) (i : H) :
    Select A (Option (Choice m) × Bool) :=
  (overlap (F.set i) W).bind fun
  | some _ => .label (none,true)
  | none => .branch (.flag (F.selected i))
    ((detect c q r (links (F.tree i))).bind fun y => .label (y,y.isSome))
    (.label (none,false))

def Recorded (F : Atlas m H) (W : Support m) (c : J) (P Q : Palette m J T K)
    (i : H) (z : Option (Choice m) × Bool) : Prop :=
  Lists F W c P Q i z.1 ∧ (z.2 = true ↔ ¬Apart (F.set i) W ∨ z.1.isSome = true)

def inspectW (w t : ℕ) := t*2 + (2 + detectW w t)

theorem inspected (hf : Covers F) (hp : Standing F c P) (hq : Standing F c Q)
    (ha : Supplies g q a P.read w h) (hb : Supplies g r a Q.read w h) (W : Support m) (i : H) :
    Selects g (inspect F W c q r i) a (Recorded F W c P Q i)
      (inspectW w (count (F.set i))) (checkH h) := by
  refine ((overlap_ok g a (F.set i) W).bind (v:=2+detectW w (count (F.set i)))
    (b:=checkH h) ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
  rintro (_|k) he
  · have hi : Apart (F.set i) W := by simpa using he
    refine (Selects.branch (w:=1) (v:=detectW w (count (F.set i))) (h:=0) (b:=checkH h)
      (e:=F.selected i) ⟨rfl,le_rfl,le_rfl⟩ ?_).weaken le_rfl (max_le (Nat.zero_le _) le_rfl)
    by_cases hs : F.selected i = true
    · rw [ite_eq_left hs,←links_length (F.tree i)]
      have hv := detected (c:=c) ha hb (l:=links (F.tree i))
        (fun _ h => hp.safe hf h) (fun _ h => hq.safe hf h)
      refine hv.map ?_
      rintro (_|⟨e,u⟩) hx
      · exact ⟨fun _ => (similarity (fun _ hj => hp.live _ (hf.inside _ _ hj))).mpr hx,
          by simp [hi]⟩
      · exact ⟨⟨⟨hs,hi⟩,hx.1,hx.2.2⟩,by simp⟩
    rw [ite_eq_right hs]
    exact Selects.label ⟨fun hh => (hs hh.1).elim,by simp [hi]⟩
  have hn := he.mp rfl
  exact Selects.label ⟨fun hh => (hn hh.2).elim,by simp [hn]⟩

variable [Fintype H]

def varied (f : Report m H) := Finset.univ.filter fun i => (f i).isSome

def touched (F : Atlas m H) (W : Support m) :=
  Finset.univ.filter fun i => ¬Apart (F.set i) W

abbrev Sheet (m : ℕ) (H : Type) := Report m H × Finset H

def Logged (F : Atlas m H) (W : Support m) (c : J) (P Q : Palette m J T K)
    (s : Sheet m H) := (∀ i, Lists F W c P Q i (s.1 i)) ∧ s.2 = touched F W ∪ varied s.1

def scan (F : Atlas m H) (W : Support m) (c : J) (q r : Reader A (Key m J T)) :
    Select A (Sheet m H) :=
  (Flow.collect (inspect F W c q r)).bind fun f =>
    .label (fun i => (f i).1,Finset.univ.filter fun i => (f i).2)

theorem scanned (hf : Covers F) (hp : Standing F c P) (hq : Standing F c Q)
    (ha : Supplies g q a P.read w h) (hb : Supplies g r a Q.read w h) (W : Support m) :
    Selects g (scan F W c q r) a (Logged F W c P Q)
      (4*m+detectW w m) (checkH h) := by
  refine ((Selects.collect (inspected hf hp hq ha hb W)).map ?_).weaken ?_ le_rfl
  · intro f he
    refine ⟨fun i => (he i).1,?_⟩
    ext i
    simpa [touched,varied] using (he i).2
  simp only [inspectW,detectW,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,←Finset.sum_mul,←Finset.mul_sum]
  have he := total_count_le F.set hf.apart
  have hh : Fintype.card H ≤ m := hf.bound.trans (Charge.count_le _)
  have ht := Nat.mul_le_mul_right (checkW w+1) (Nat.mul_le_mul_left 17 he)
  omega

variable {f : Report m H}

omit [DecidableEq K] in
theorem unchanged (hf : ∀ i, Lists F W c P Q i (f i))
    (hi : F.selected i = true) (ht : i ∉ touched F W ∪ varied f) :
    Similar (F.tree i) P.C Q.C (probe P c) (probe Q c) := by
  have h := hf i
  have h₀ : Apart (F.set i) W := by
    by_contra hn
    exact ht (Finset.mem_union_left _ (by simp [touched,hn]))
  have h₁ : f i = none := by
    by_contra hn
    exact ht (Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,Option.isSome_iff_ne_none.mpr hn⟩))
  rw [h₁] at h
  exact h ⟨hi,h₀⟩

theorem touched_le (hf : Covers F) (W : Support m) :
    (touched F W).card ≤ count W := by
  have h (i : ↥(touched F W)) : ∃ j, F.set i.val j = true ∧ W j = true := by
    have hi := (Finset.mem_filter.mp i.property).2
    unfold Apart at hi
    push Not at hi
    simpa using hi
  let q : ↥(touched F W) → {j // W j = true} := fun i => ⟨(h i).choose,(h i).choose_spec.2⟩
  have he : Function.Injective q := by
    intro i j hij
    have hj := (h j).choose_spec.1
    rw [←(show (h i).choose = (h j).choose from congrArg Subtype.val hij)] at hj
    exact Subtype.ext (hf.unique (h i).choose_spec.1 hj)
  have hc := Fintype.card_le_of_injective q he
  rw [Fintype.card_coe,Fintype.card_subtype] at hc
  exact hc

end Rank2.Forest.Retry

