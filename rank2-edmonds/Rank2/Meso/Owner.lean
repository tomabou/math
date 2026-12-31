import Rank2.Meso.Locations
import Rank2.Meso.Related
import Rank2.Meso.Fetch

/-! For every requested column, inspect the trees until the owner is
found. The owner is unique; no tree index is obtained by an oracle.
For each query the directory is materialized from one previously
determined membership bit, a selection bit and a pivot address per
tree. Only this table and the queried address enter the lookup. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso.Cache
open Code Run Finset Forest Delay

variable {I K : Type} [Fintype I] [Field K] [DecidableEq K]
  {W : Wire} {x : W K} {h : K → ℕ} {d w m b n p H : ℕ}

abbrev Entries (m : ℕ) (J : Type) := Table J (Both Flag (Both Flag (Addr (Line m))))

def directory (Y : Memory m p) (j : Line m) : Code W (Entries m Y.nodes) :=
  .tab fun i => .pair (.flag (Y.forest.set i j.1))
    (.pair (.flag (Y.forest.selected i)) (.addr (Y.forest.outPivot i)))

def rows (Y : Memory m p) (j : Line m) (i : Y.nodes) :=
  (Y.forest.set i j.1,Y.forest.selected i,Y.forest.outPivot i)

theorem directory_ok (Y : Memory m p) (j : Line m) (h : K → ℕ) (x : W K) :
    Meets ((directory Y j).run h x) (rows Y j) (Fintype.card Y.nodes*5) 0 :=
  Code.tab_meets (w := 3) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)

def choosePivot {J : Type} [Fintype J] (j : Line m) (i : J) :
    Code (Entries m J) (Addr (Line m)) :=
  .cond (.seq (.atIdx .arg i) (.seq .snd .fst))
    (.seq (.atIdx .arg i) (.seq .snd .snd)) (.addr j)

theorem choosePivot_ok (Y : Memory m p) (j : Line m) (i : Y.nodes)
    (hi : Y.forest.set i j.1 = true) (h : K → ℕ) :
    Meets ((choosePivot j i).run h (rows Y j)) (rep Y j) 5 0 := by
  have ha := Y.cover.inside i _ hi
  simp only [rep,dite_eq_left ha,Y.cover.unique (Y.cover.owner_mem j.1 ha) hi]
  have hv : Meets ((Code.seq (.atIdx .arg i) (.seq .snd .fst) :
      Code (Entries m Y.nodes) Flag).run h (rows Y j)) (Y.forest.selected i) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine Code.cond_meets hv (w' := 2) (b' := 0) ?_
  cases he : Y.forest.selected i with
  | true => exact ⟨rfl,le_rfl,le_rfl⟩
  | false => exact ⟨rfl,show 1 ≤ 2 by decide,le_rfl⟩

def locate {J : Type} [Fintype J] (j : Line m) : List J → Code (Entries m J) (Addr (Line m))
  | [] => .addr j
  | i::l => .cond (.seq (.atIdx .arg i) .fst) (choosePivot j i) (locate j l)

theorem locate_ok (Y : Memory m p) (j : Line m) (l : List Y.nodes)
    (hl : ∀ i, Y.forest.set i j.1 = true → i ∈ l) (h : K → ℕ) :
    Meets ((locate j l).run h (rows Y j)) (rep Y j) (3*l.length+5) 0 := by
  induction l with
  | nil =>
    have ha : ¬ Y.forest.active j.1 = true := by
      intro hj
      obtain ⟨i,hi⟩ := Y.cover.cover _ hj
      exact List.not_mem_nil (hl i hi)
    rw [rep,dite_eq_right ha]
    exact ⟨rfl,show 1 ≤ 5 by decide,le_rfl⟩
  | cons i l ih =>
    have hf : Meets ((Code.seq (.atIdx .arg i) .fst : Code (Entries m Y.nodes) Flag).run h (rows Y j))
        (Y.forest.set i j.1) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
    rw [locate,List.length_cons]
    cases hi : Y.forest.set i j.1 with
    | false =>
      have hs (t : Y.nodes) (ht : Y.forest.set t j.1 = true) : t ∈ l := by
        rcases List.mem_cons.mp (hl t ht) with rfl|he
        · simp [hi] at ht
        · exact he
      rw [hi] at hf
      exact (Code.cond_meets hf (p := choosePivot j i) (q := locate j l)
        (ih hs)).weaken (by omega) le_rfl
    | true =>
      rw [hi] at hf
      exact (Code.cond_meets hf (p := choosePivot j i) (q := locate j l)
        (choosePivot_ok Y j i hi h)).weaken (by omega) le_rfl

def request (Y : Memory m p) (e : I → Line m) : I ⊕ I → Line m :=
  Sum.elim e (rep Y ∘ e)

def columns (Y : Memory m p) (e : I → Line m) : Locations (I ⊕ I) (Line m) where
  next := fun j => match j with
    | .inl i => .addr (e i)
    | .inr i => .seq (directory Y (e i)) (locate (e i) univ.toList)

omit [Fintype I] in
theorem columns_ok (Y : Memory m p) (e : I → Line m) (h : K → ℕ) (x : W K) (j : I ⊕ I) :
    Meets (((columns Y e).next j).run h x) (request Y e j) (8*m+5) 0 := by
  cases j with
  | inl i =>
    have hv : Meets ((Code.addr (e i) : Code W _).run h x) (e i) 1 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    exact hv.weaken (by omega) le_rfl
  | inr i =>
    have hm := Code.seq_meets (directory_ok Y (e i) h x)
      (locate_ok Y (e i) univ.toList (fun _ _ => by simp) h)
    rw [length_toList,card_univ] at hm
    have hn := Y.cover.bound.trans (Charge.count_le _)
    exact hm.weaken (by omega) le_rfl

theorem request_set (Y : Memory m p) (e : I → Line m) :
    univ.image (request Y e) = needs Y (univ.image e) := by
  ext j
  simp only [needs,mem_union,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr i => exact Or.inr ⟨e i,⟨i,rfl⟩,rfl⟩
  · rintro (⟨i,rfl⟩|⟨_,⟨i,rfl⟩,rfl⟩)
    · exact ⟨Sum.inl i,rfl⟩
    · exact ⟨Sum.inr i,rfl⟩

theorem marks_ok (hr : Room m n p b d w H) (hi : Fintype.card I ≤ 4*b)
    (Y : Memory m p) (e : I → Line m) :
    (columns Y e).showAll.For (needs Y (univ.image e)) w := by
  intro K _ _ h W x
  have hm := Locations.showAll_ok (columns_ok Y e h x)
  rw [request_set,Fintype.card_sum] at hm
  have he : 8*m+5+2 ≤ 8*width m := by unfold width;omega
  have ha := (Nat.mul_le_mul (show Fintype.card I + Fintype.card I ≤ 8*b by omega) he).trans
    hr.mul.swap.outer
  have hu := (roomLine m).trans hr.mul.large
  exact hm.weaken (by omega) le_rfl

end Rank2.Meso.Cache
