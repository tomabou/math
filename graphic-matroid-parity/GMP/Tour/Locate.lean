import GMP.Tour.Edits

/-!
# Locating both ends of a changed edge

A lookup can itself be a program with loops over owned translation
tables. The caller must receive its entire lookup environment unchanged.
-/

namespace GMP.Tour

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell

def lookupPair (lookup : Digit) (a : Points) (i : ℕ) :=
  Cost.bind (Cost.read a i (0,0)) fun v =>
  Cost.bind (lookup v.1) fun x =>
  Cost.bind (lookup v.2) fun y =>
  ret (x,y)

def locate (lookup : Digit) (a : Points) :=
  Cost.bind (size a) fun n => fill (0,0) n (lookupPair lookup a)

section Syntax

variable {F E : Type} [Field F] [DecidableEq F] {f : E → Digit}

def RankReader (F : Type) [Field F] [DecidableEq F] (f : E → Digit) :=
  Checked F (fun z : E × ℕ => keep z (f z.1 z.2))

theorem RankReader.left {X : Type} (h : RankReader F f) :
    RankReader F (fun z : E × X => f z.1) := by
  have mv : Move F (fun z : (E × X) × ℕ => (z.1.2,z.1.1,z.2)) := by certify_cost
  have back : Move F (fun z : X × (E × ℕ) × ℕ => (((z.2.1.1,z.1),z.2.1.2),z.2.2)) := by
    certify_cost
  exact .input mv (.output (.frame h) back)

theorem RankReader.atIndex {i : E → ℕ} (h : RankReader F f) (hi : View F i) :
    Checked F (fun z => keep z (f z (i z))) :=
  .input (.save .index hi) (.output h (.split .fst .arg))

theorem checkedLookupPair (h : RankReader F f) :
    Checked F (fun z : (E × Points) × ℕ => keep z (lookupPair (f z.1.1) z.1.2 z.2)) := by
  unfold lookupPair
  apply letKeep
  · certify_cost
  have first := (h.left (X := Points) |>.left (X := ℕ) |>.left (X := ℕ × ℕ))
  have last := first.left (X := ℕ)
  have out : Move F (fun z : ((((E × Points) × ℕ) × ℕ × ℕ) × ℕ) × ℕ =>
      (z.1.1.1,z.1.2,z.2)) := by certify_cost
  exact .pipe (first.atIndex (.fst (.snd .arg)))
    (.pipe (last.atIndex (.snd (.snd (.fst .arg)))) (.value out))

theorem checkedLocate (h : RankReader F f) :
    Checked F (fun z : E × Points => keep z (locate (f z.1) z.2)) := by
  unfold locate
  apply letKeep
  · certify_cost
  let D := (E × Points) × ℕ
  have mv : Move F (fun z : D × ℕ => (((z.1.1.1,z.1.2),z.1.1.2),z.2)) := by certify_cost
  have rev : Move F (fun z : (((E × ℕ) × Points) × ℕ) × ℕ × ℕ =>
      ((((z.1.1.1.1,z.1.1.2),z.1.1.1.2),z.1.2),z.2)) := by certify_cost
  have body : Checked F (fun z : D × ℕ => keep z (lookupPair (f z.1.1.1) z.1.1.2 z.2)) :=
    .input mv (.output (checkedLookupPair (h.left (X := ℕ))) rev)
  have sc : Scalar F (ℕ × ℕ) := .pair .index .index
  have run := checkedGenerate (g := fun z : D => lookupPair (f z.1.1) z.1.2)
    sc (.snd .arg) (.lit sc (0,0)) body
  exact checkedKeepMove run .fst

end Syntax

structure ReadsRank (L c : ℕ) (f : Digit) (rank : ℕ → ℕ) : Prop where
  value : ∀ t < L, (f t).1 = rank t
  price : ∀ t < L, (f t).2 ≤ c

variable {L c marker : ℕ} {prev post rank : ℕ → ℕ} {f : Digit} {a : Points}

theorem locate_spec (r : ReadsRank L c f rank) (h : Changes L marker prev post a) :
    let z := locate f a
    Located rank a z.1 ∧ z.2 ≤ 5+a.size*(2*c+11) := by
  have entry (i : ℕ) (hi : i < a.size) :
      let v := point a false i
      (lookupPair f a i).1 = (rank v.1,rank v.2) ∧ (lookupPair f a i).2 ≤ 2*c+4 := by
    have left := (h.fit (2*i) (by omega)).1
    have right := (h.fit (2*i+1) (by omega)).1
    rw [leg_left] at left
    rw [leg_right] at right
    have rd : Cost.read a i (0,0) = (point a false i,1) := rfl
    simp only [lookupPair,Cost.bind,rd,ret,r.value _ left,r.value _ right]
    have := r.price _ left
    have := r.price _ right
    exact ⟨trivial,by omega⟩
  obtain ⟨sz,atIndex,cost⟩ := fill_spec (0,0) (fun i hi => (entry i hi).2)
  refine ⟨⟨sz,?_⟩,?_⟩
  · intro i hi
    change point (fill (0,0) a.size (lookupPair f a)).1 false i = _
    rw [point,atIndex _ hi]
    exact (entry i hi).1
  simp only [locate,Cost.bind,size]
  rw [show 2*c+11 = 2*c+4+7 by omega]
  omega

def fetch (p : Points) (i : ℕ) :=
  Cost.bind (Cost.read p i (0,0)) fun x => ret x.2

theorem checkedFetch {F : Type} [Field F] [DecidableEq F] : RankReader F fetch := by
  unfold RankReader fetch
  apply letKeep
  · certify_cost
  exact .value (by certify_cost)

theorem fetch_spec (p : Points) (L : ℕ) : ReadsRank L 2 (fetch p) (rankAt p) :=
  ⟨fun _ _ => rfl,fun _ _ => le_rfl⟩

end GMP.Tour
