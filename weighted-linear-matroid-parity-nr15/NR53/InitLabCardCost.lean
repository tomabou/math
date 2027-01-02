import NR53.InitLabAdvanceCost
import NR53.WideLabEvent

/-! A transcript entry is computed by reading the current pin, group slope, scalar coefficient, length and height. Each entry witnesses a genuine hot axis when its bit is set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ}
open Reserve.Bundle
open Archive.Wide
variable {d₀ : Reserve.Shelf} {s₀ : Finset (Fin n)} {u₁ : Shears F}
  {c : Mem F} {prev : Mem Bool} {e : Event F}

def isHot (a : PriceIndex) (i : ℕ) : Bool :=
  decide (groupSlope a (a.1.1 i) = 1)

theorem isHot_eq (h : CountsFor w A) (i : Fin n) :
    isHot A i.val = Archive.flags x i.val := by
  apply Bool.eq_iff_iff.mpr
  rw [isHot,decide_eq_true_eq,h.1.key,h.slope,Archive.flags,w.wide]
  by_cases e : w.guide.stage.level i = 2
  · simp [e]
  by_cases a : w.guide.stage.level i = 1 <;> simp [a,e]

def noCard (F : Type) [Field F] : Touch F := (false,0,0,0,0,0)

def cardAt (a : PriceIndex) (c : Mem F) (i : ℕ) (l : ℕ × ℕ) : Touch F :=
  (isHot a i,i,a.1.1 i,c i,l)

def cards (a : PriceIndex) (c : Mem F) (l : Mem (ℕ × ℕ)) (d : Ids) :
    Archive.File (Touch F) :=
  (d.1,tab (noCard F) d.1 (fun k => cardAt a c (d.2 k) (l (d.2 k))))

theorem read_card (a : PriceIndex) (c : Mem F) (l : Mem (ℕ × ℕ)) (d : Ids)
    (h : k < d.1) :
    (cards a c l d).2 k = cardAt a c (d.2 k) (l (d.2 k)) :=
  tab_in (noCard F) (fun k => cardAt a c (d.2 k) (l (d.2 k))) h

theorem shows_cards (f : CountsFor w A) (g : ∀ i : Fin n, c i.val = w.guide.coeff i)
    {l : Mem (ℕ × ℕ)} (s : ∀ i : Fin n, prev i.val = false →
      l i.val = ((x.2 i.val).1,(x.2 i.val).2.1))
    (u : SparseKeys.Bounded n d)
    (a : ∀ i : Fin n, Archive.flags x i.val = true → (prev i.val = false ∨ changeAt x i.val) →
      Reserve.occurs d i.val) :
    Archive.Wide.Shows x n prev ((elapsed x,Archive.now x),cards A c l d) := by
  refine ⟨rfl,rfl,?_,?_⟩
  · intro k b
    change k < d.1 at b
    change ((cards A c l d).2 k).1 = true → Archive.Wide.Matches x n prev ((cards A c l d).2 k)
    rw [read_card _ _ _ _ b]
    let i : Fin n := ⟨d.2 k,u k b⟩
    intro h
    refine ⟨i.isLt,(isHot_eq f i).symm.trans h,?_,?_,s i⟩
    · exact (f.1.key i).trans (w.pin i).symm
    exact (g i).trans (w.view.value i).symm
  intro i b h p
  obtain ⟨k,y,t⟩ := a ⟨i,b⟩ h p
  refine ⟨k,y,?_⟩
  change ((cards A c l d).2 k).1 = true ∧ ((cards A c l d).2 k).2.1 = i
  rw [read_card _ _ _ _ y,t]
  exact ⟨(isHot_eq f ⟨i,b⟩).trans h,rfl⟩

/-! The values of lengths and heights used by a touch are evaluated only at selected addresses. The count includes the inactive slots. -/
theorem fixed_hot {a : X → PriceIndex} {i : X → ℕ} (b : Fixed F a) (r : Fixed F i) :
    Fixed F (fun x => isHot (a x) (i x)) :=
  (fixed_groupSlope b (b.fst.fst.get r)).sameInt (.int 1)

theorem fixed_card {a : X → PriceIndex} {c : X → Mem F} {i : X → ℕ} {l : X → ℕ × ℕ}
    (b : Fixed F a) (q : Fixed F c) (r : Fixed F i) (v : Fixed F l) :
    Fixed F (fun x => cardAt (a x) (c x) (i x) (l x)) :=
  (fixed_hot b r).pair (r.pair ((b.fst.fst.get r).pair ((q.get r).pair v)))

theorem fixed_noCard (F X : Type) [Field F] [DecidableEq F] :
    Fixed F (fun _ : X => noCard F) := by
  have z := Fixed.num (F:=F) (X:=X) 0
  exact (Fixed.bit false).pair (z.pair (z.pair ((Fixed.lit 0).pair (z.pair z))))

/-! A single initial pass over all axes is sufficient even when the first partition already contains hot groups. -/
abbrev FirstTouch (F : Type) := ℕ × Mem (Pile F) × PriceIndex × Mem F

def basicInfo (a : Mem (Pile F)) (i : ℕ) := ((a i).1,(a i).2.1)

def firstCards (b : FirstTouch F) :=
  cards b.2.2.1 b.2.2.2 (basicInfo b.2.1) (serial b.1)

theorem first_shows (f : CountsFor w A) (g : ∀ i : Fin n, c i.val = w.guide.coeff i) :
    Archive.Wide.Shows x n (fun _ => false)
      ((elapsed x,Archive.now x),firstCards (n,(thin x).2,A,c)) :=
  shows_cards f g (fun _ _ => rfl)
    (fun i h => (serial_occurs n _).mp ⟨i,h,rfl⟩) (fun i _ _ => (serial_occurs ..).mpr i.isLt)

def firstDense (v : FirstTouch F) : Archive.File (Touch F) :=
  (v.1,tab (noCard F) v.1 (fun i => cardAt v.2.2.1 v.2.2.2 i (basicInfo v.2.1 i)))

theorem first_dense (v : FirstTouch F) : firstDense v = firstCards v := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i < v.1 <;> simp [firstDense,firstCards,cards,serial,tab,h]

set_option maxHeartbeats 260000 in
theorem first_cards_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (FirstTouch F) (Archive.File (Touch F))) (C : ℕ), ∀ v,
      (p.run v).1 = firstCards v ∧ (p.run v).2 ≤ C*(v.1+1) := by
  let T := fun v : FirstTouch F => ((v.1+1:ℕ):ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have l (v : FirstTouch F) : (v.1:ℝ) ≤ T v := Nat.cast_le.mpr (Nat.le_succ _)
  have q := Fixed.var (F:=F) (X:=FirstTouch F)
  have u := Fixed.var (F:=F) (X:=FirstTouch F × ℕ)
  have g := u.fst.snd.fst.get u.snd
  have f := fixed_card u.fst.snd.snd.fst u.fst.snd.snd.snd u.snd (g.fst.pair g.snd.fst)
  have k := q.fst.payTab (fixed_noCard F (FirstTouch F)) f id h l
  have r : Paid F id firstDense T := (q.fst.paid id h).pair k
  obtain ⟨p,C,s⟩ := r
  refine ⟨p,C,fun v => ⟨(s v).1.trans (first_dense v),?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*((v.1+1:ℕ):ℝ) from (s v).2)

/-! If an axis changes from cold to hot, either the axis itself was edited or the set of axes pointing to that root changed. The lists of old and new pins therefore suffice. -/
theorem marked_edit (a b : PriceIndex) (p : ListsAxes d₀ s₀) {i : Fin n} (u : i ∈ s₀) :
    hit (stamps a.1.1 b.1.1 d₀.1) i.val :=
  (stamps_seen ..).mpr (Or.inr ((p.has i).mpr u))

theorem fresh_hot (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (p : ListsAxes d₀ s₀)
    (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (l : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i)
    (i : Fin n) (h : Archive.flags (hopBack x) i.val = true) (j : Archive.flags x i.val = false) :
    hit (stamps A.1.1 A'.1.1 d₀.1) i.val := by
  by_contra r
  have a : i ∉ s₀ := mt (marked_edit A A' p) r
  have u := (v.wide i).mp h
  have b : w.guide.stage.level i ≠ 2 := fun y =>
    Bool.false_ne_true (j.symm.trans ((w.wide i).mpr y))
  by_cases q : v.guide.stage.pin i = i
  · have z := quiet_slope v (i:=i) f g p e l (by rw [q];exact r)
    rw [g.slope,← e i a,f.slope,u,ite_eq_right b] at z
    split at z <;> norm_num at z
  have c := (other_status v i i rfl q).mpr u
  exact b ((other_status w i i rfl (by rw [e i a];exact q)).mp ((l i a).mpr c))

theorem has_change (w : Look R x P) (i : Fin n) (h : changeAt x i.val) :
    i ∈ w.relabeled ∨ i ∈ w.injected := by
  rcases h with a|a
  · left
    refine mem_filter.mpr ⟨mem_univ _,fun e => a ?_⟩
    rw [dest,w.pin,w.state.root.data.hub]
    exact congrArg Fin.val e
  right
  exact mem_filter.mpr ⟨mem_univ _,fun e => a ((w.view.value i).trans e)⟩

/-! At the final stop only the axes that were cold just before the stop need a final length and height. This last pass does not need a subsequent guide or any scan. -/
abbrev LastTouch (F : Type) := ℕ × ReaderIn F × ℕ

def lastInfo (s : ReaderIn F) (t i : ℕ) := (predict s t i).1

def lastTable (b : LastTouch F) :=
  tab (0,0) b.1 (lastInfo b.2.1 b.2.2)

theorem InDate.rest (r : InDate w old z) (f : CountsFor w A)
    (i : ℕ) (h : i < n) (a : Archive.flags x i = false) :
    lastInfo (peek old A z) (elapsed x) i =
      (((hopBack x).2 i).1,((hopBack x).2 i).2.1) := by
  have b : w.guide.stage.level ⟨i,h⟩ ≠ 2 := fun u =>
    Bool.false_ne_true (a.symm.trans ((w.wide _).mpr u))
  exact congrArg Prod.fst (r.predict_eq f _ b)

theorem InDate.last_eq (r : InDate w old z) (f : CountsFor w A)
    (i : ℕ) (h : i < n) (a : Archive.flags x i = false) :
    lastTable (n,peek old A z,elapsed x) i =
      (((hopBack x).2 i).1,((hopBack x).2 i).2.1) :=
  (tab_in (0,0) (lastInfo (peek old A z) (elapsed x)) h).trans (r.rest f i h a)

theorem last_table_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (LastTouch F) (Mem (ℕ × ℕ))) (C : ℕ), ∀ v,
      (p.run v).1 = lastTable v ∧ (p.run v).2 ≤ C*(v.1+1) := by
  let T := fun v : LastTouch F => ((v.1+1:ℕ):ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have l (v : LastTouch F) : (v.1:ℝ) ≤ T v := Nat.cast_le.mpr (Nat.le_succ _)
  have q := Fixed.var (F:=F) (X:=LastTouch F)
  have v := Fixed.var (F:=F) (X:=LastTouch F × ℕ)
  have g := (fixed_predict v.fst.snd.fst v.fst.snd.snd v.snd).fst
  have r : Paid F id lastTable T :=
    q.fst.payTab ((Fixed.num 0).pair (.num 0)) g id h l
  obtain ⟨p,C,s⟩ := r
  refine ⟨p,C,fun v => ⟨(s v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*((v.1+1:ℕ):ℝ) from (s v).2)

/-! The next event merges the changed addresses with the new coefficient support. Predicted headers are evaluated only for those candidate addresses. -/
abbrev NextTouch (F : Type) := ReaderIn F × ℕ × PriceIndex × Shears F × Ids

def cardIds (b : NextTouch F) :=
  updatesAt b.1.2.1 b.2.2.1 b.2.2.2.2 b.2.2.2.1.2.1

def nextCards (b : NextTouch F) :=
  cards b.2.2.1 b.2.2.2.1.1 (lastInfo b.1 b.2.1) (cardIds b)

theorem next_size (b : NextTouch F) :
    (nextCards b).1 ≤ 3*b.2.2.2.2.1+b.2.2.2.1.2.1.1 :=
  updates_le ..

theorem next_small (f : CountsFor w A) (g : CountsFor v A') (p : ListsAxes d₀ s₀)
    (s : ShearsFor v u₁) :
    SparseKeys.Bounded n (updatesAt A A' d₀.1 u₁.2.1) := by
  intro i h
  have y : Reserve.occurs (updatesAt A A' d₀.1 u₁.2.1)
      ((updatesAt A A' d₀.1 u₁.2.1).2 i) := ⟨i,h,rfl⟩
  generalize (updatesAt A A' d₀.1 u₁.2.1).2 i = j at y ⊢
  rw [updates_hit,stamps_seen] at y
  rcases y with (((⟨k,z,e⟩|⟨k,z,e⟩)|z)|z)
  · obtain ⟨l,_,rfl⟩ := (p.hit_iff _).mp z
    rw [← e,f.1.key]
    exact Fin.isLt _
  · obtain ⟨l,_,rfl⟩ := (p.hit_iff _).mp z
    rw [← e,g.1.key]
    exact Fin.isLt _
  · obtain ⟨l,_,rfl⟩ := (p.hit_iff _).mp z
    exact l.isLt
  obtain ⟨l,_,rfl⟩ := (s.2.hit_iff _).mp z
  exact l.isLt

theorem InDate.next_shows (r : InDate w old z)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A') (s : ShearsFor v u₁)
    (p : ListsAxes d₀ s₀) (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (l : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i) (b : v.relabeled ⊆ s₀) :
    Archive.Wide.Shows (hopBack x) n (Archive.flags x)
      ((elapsed (hopBack x),Archive.now (hopBack x)),
      nextCards (peek old A z,elapsed x,A',u₁,d₀.1)) := by
  refine shows_cards g s.1 (l:=lastInfo (peek old A z) (elapsed x))
    (fun i => r.rest f _ i.isLt) (next_small f g p s) ?_
  intro i h y
  change Reserve.occurs (updatesAt A A' d₀.1 u₁.2.1) i.val
  rw [updates_hit]
  rcases y with a|a
  · exact .inl (fresh_hot v f g p e l i h a)
  rcases has_change v i a with t|t
  · exact .inl (marked_edit A A' p (b t))
  exact .inr ((s.2.has i).mpr t)

end NR53.Front.Look.ScanEnv.Initial
