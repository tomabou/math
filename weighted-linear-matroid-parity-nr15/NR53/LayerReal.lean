import NR53.LayerRead
import NR53.LayerMeet

/-! A common certificate for all price queries at the final round,
with the original real pairs in their actual input order. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse.Heads
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}

def edges (p r N : ℕ) := originals (embed p r (N+1))

structure Audit (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) : Prop where
  timed : ((cfg J S N).view t).Timed a
  core : (cfg J S N).Core t
  blocks : t.Blocks (cfg J S N).base
  marked : (cfg J S N).Marked (edges p r N) t
  reads : ((cfg J S N).view t).Reads (cfg J S N).model t a ((cfg J S N).status t)
    (cfg J S N).roots.toFinset (edges p r N) t.dummy

theorem audit (h : Tall z d) :
    Audit (pairsAt z.1 z.2) (unitsAt z.1 z.2) (frameAt z (d/2+1)) (d/2) := by
  have cap : 2*z.1.pairs ≤ reserve z := Nat.le_add_right _ _
  obtain ⟨P,b,m,_,i⟩ := named_tracker (initial z) cap
  obtain ⟨t,ds,x,y,w⟩ := Ladder.Wall.hit h
  have v := (scheduleLog_hit w).1
  rw [equal_schedule (initial z) cap] at v
  have g := b.hitAudit m i (table_support (initial z) _) v
  have ok := g.2.1
  rw [logged_eq w]
  exact ⟨ok.2.1.clock,(b.table _ g.1.good).toCore,ok.1.blocks,ok.2.2,ok.2.2.reads setup_lines.toOriginals ok.1.age⟩

def column (r N : ℕ) (i : Fin p) (b : Bool) : Node p r N := .inl (i,b)

theorem edge (r N : ℕ) (i : Fin p) :
    (column r N i false,column r N i true) ∈ edges p r N :=
  mem_image.mpr ⟨i,mem_univ _,rfl⟩

theorem Audit.original (u : Audit J S t a) (i : Fin p) :
    let v := (cfg J S N).view t
    let x := column r N i false
    let y := column r N i true
    ∃ k, ((cfg J S N).frozen t a).StampedAt v.time x y k ∧
      UMP.Frozen.RealStamp (label J S t a x) (label J S t a y) k := by
  have m := edge r N i
  exact (u.marked.real _ m).freeze (u.reads.real _ m).1 (u.reads.real _ m).2

theorem Audit.extra (u : Audit J S t a) (m : q ∈ t.dummy) :
    ∃ k, ((cfg J S N).frozen t a).StampedAt ((cfg J S N).view t).time q.1 q.2 k ∧
      label J S t a q.1 + label J S t a q.2 = k := by
  obtain ⟨k,b,e,l,r⟩ := (u.marked.dummy _ m).dummy (u.reads.dummy _ m).1 (u.reads.dummy _ m).2
  refine ⟨k,e,?_⟩
  unfold label
  change ((cfg J S N).frozen t a).level q.1 + ((cfg J S N).frozen t a).level q.2 = _
  rw [frozen,l,r]
  omega

end

/-! Discovery always appends a real endpoint. The append-only buckets
retain this witness through all subsequent pivot and merge operations. -/
section
open UMP.HI UMP.HI.Config UMP.HI.Model Finset
variable {V F : Type} {s t : UMP.HI.State V F} {c : Config V}
  {x y b : V} {k j : ℕ} {H K : Finset V} {mask : V → Bool}
variable [DecidableEq V] [Fintype V] [Field F] [DecidableEq F]
    {P : UMP.HI.State V F → Prop} {E : Finset (V × V)}
    {A : V → V → F}

section

def Indicated (E : Finset (V × V)) (s : UMP.HI.State V F) :=
  ∀ e ∈ E, ¬s.Listed e.1 → ¬s.Listed e.2 → s.known e.1 = false ∧ s.known e.2 = false

omit [DecidableEq F] in
theorem Indicated.discovery (a : Indicated E s) (v : c.Lines E) (sp : c.Space s)
    (hy : c.mate (c.mate y) = y) (k : ℕ) (x : V) (b : Bool) :
    Indicated E (c.discover s k x y b) := by
  have slots (i : V) : (c.discover s k x y b).Listed i ↔ s.Listed i ∨ i = c.mate y := by
    cases b
    · exact add_listed _ _ _ _ _ _
    · exact add_listed ((c.prepare s x y).pivot (c.make s x y (c.pair y))) c
        (s.path x ++ [_,_]) y (some _) i
  have know (i : V) (r : c.real i = true) (m : c.pair y i = false)
      (old : s.known i = false) : (c.discover s k x y b).known i = false := by
    have f := sp.originals (u := x) (y := y) (mask := c.pair y) (x := i) (.inl r)
    cases b
    · change (s.known i || c.pair y i) = false
      simp [old,m]
    · let d := c.make s x y (c.pair y)
      change (s.known i || c.pair y i || i == d.bud || i == d.tip) = false
      simp [old,m,d,f.1,f.2]
  intro e he x₀ y₀
  rw [slots,not_or] at x₀ y₀
  have u := a e he x₀.1 y₀.1
  rcases v.paired.classify hy he with rfl|rfl|⟨l,r⟩
  · exact (y₀.2 rfl).elim
  · exact (x₀.2 rfl).elim
  exact ⟨know _ (v.flags e he).1 l u.1,know _ (v.flags e he).2 r u.2⟩

omit [DecidableEq F] in
theorem Indicated.merge (a : Indicated E s) (v : c.Lines E) (sp : c.Space s)
    (x y : V) (k : ℕ) : Indicated E (c.merge s k x y) := by
  unfold Config.merge
  split
  · exact a
  · next b _ =>
    split
    · split
      · exact a
      · next g _ =>
        let d := c.make s b.left g (b.inside s)
        let w := s.pivot d
        have old (i : V) (q : s.Listed i) : (c.insertArm s k x y b d).Listed i :=
          (install_listed (s := w) (c := c) (z := i) (w.batch c b)
            (w.armsPath b x y) (some (d.g,d.bud))).mpr (.inl q)
        have keep (i : V) (r : c.real i = true) (m : s.known i = false) :
            (c.insertArm s k x y b d).known i = false := by
          have h : d.old i := sp.originals (.inl r)
          change (s.known i || i == d.bud || i == d.tip) = false
          simp [m,h.1,h.2]
        intro e m l r
        have t := a e m (mt (old _) l) (mt (old _) r)
        exact ⟨keep _ (v.flags e m).1 t.1,keep _ (v.flags e m).2 t.2⟩
    · intro e m l r
      have old (i : V) (q : s.Listed i) : (c.reuse s k x y b).Listed i :=
        (install_listed (s := s) (c := c) (z := i) (s.batch c b) (s.armsPath b x y) none).mpr (.inl q)
      exact a e m (mt (old _) l) (mt (old _) r)

end

/-! If neither endpoint is in a bucket, the original line is still unseen.
The argument handles a hit in a partially examined bucket. -/
theorem changed (a : c.SearchTree P) (v : c.Lines E)
    (step : c.model.Mutation P s k t) (u : Indicated E s) : Indicated E t := by
  have sp := a.inv.space _ step.ready.good
  cases step with
  | @grow i j x y scan _ _ _ inp =>
    exact u.discovery v sp (v.inv y (List.mem_of_getElem? inp)) _ _ _
  | @blossom h i j x y =>
    exact u.merge v sp x y k

theorem indicated (v : c.Lines E) (q : Tracker c A) (j : ℕ) :
    Indicated E (c.before A j).state := by
  obtain ⟨P,_,a,_,_,init⟩ := q.exists_tree
  have good := (a.inv.paths.updates.law.strengthen (Q := Indicated E)
    (fun step => changed a v step)).rounds_spec ⟨init,fun _ _ _ _ => ⟨rfl,rfl⟩⟩ (a.fit init) j
  change Ensures _ _ (c.before A j) at good
  cases e : c.before A j with
  | done t =>
    rw [e] at good
    exact (show c.model.Ready (fun s => P s ∧ Indicated E s) j t from good).good.2
  | hit t k x y =>
    rw [e] at good
    exact (show c.model.Hit (fun s => P s ∧ Indicated E s) t k x y from good).1.2

theorem dormant (a : c.Core s) (v : s.Blocks c.base) (x y : V) (neq : x ≠ y)
    (l : s.known x = false) (r : s.known y = false)
    (h : (c.view s).Real x y) :
    (c.view s).Blank x ∧ (c.view s).Blank y := by
  have no (H) (u : H ∈ s.cuts) (m : x ∈ H) (n : y ∈ H) : False :=
    neq (a.single _ r _ (v.closed _ u _ m _ n))
  rcases h with ⟨p,q,_⟩|⟨_,⟨_,m,_⟩|⟨_,H,q,_⟩⟩|⟨_,⟨_,m,_⟩|⟨_,H,q,_⟩⟩
  · exact ⟨p,q⟩
  · exact Bool.noConfusion (r.symm.trans m)
  · exact (no H q.1 q.2.1 q.2.2.1).elim
  · exact Bool.noConfusion (l.symm.trans m)
  · exact (no H q.1 q.2.2.1 q.2.1).elim

end

/-! Two endpoint values from one live slot and the first common timestamp.
This also covers lines seen in the final incomplete round. -/
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced UMP.HI.Reverse.Heads
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}

def realPair (f : File F) (x y k : ℕ) : ℤ × ℤ :=
  let u := lastPanel f
  let m := 2*(k:ℤ)+2
  if listed u x then (heightAt u x,m-heightAt u x)
  else if listed u y then (m-heightAt u y,heightAt u y)
  else (f.1.1+1,f.1.1+1)

def lineLevels (f : File F) (i : ℕ) :=
  realPair f (2*i) (2*i+1) (meet f (2*i) (2*i+1))

structure Data (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (f : File F) : Prop where
  audit : Audit J S t a
  times : Times t a f
  view : Displays J S N t (lastPanel f)
  slots : Indicated (edges p r N) t
  status : ∃ M : Three.Data J S F, workset M N t

theorem data (c : Simulation F) (h : Tall z d) :
    Data (pairsAt z.1 z.2) (unitsAt z.1 z.2) (frameAt z (d/2+1)) (d/2) (file c z d) :=
  ⟨audit h,times c h,(mapped c h).view,indicated setup_lines
    (tracker (initial z) (Nat.le_add_right _ _)) _,_,status_at z _⟩

theorem Data.line (u : Data J S t a f) (i : Fin p) :
    lineLevels f i.val =
      (label J S t a (column r N i false), label J S t a (column r N i true)) := by
  let v := lastPanel f
  let x := column r N i false
  let y := column r N i true
  obtain ⟨M,ok⟩ := u.status
  have see (z : Node p r N) (h : listed v (ident z) = true) :
      label J S t a z = heightAt v (ident z) := by
    have m := (listed_iff u.view).mp h
    rw [label_old _ _ _ (listed_label (source ok) m).1,height_eq u.view ok m]
  obtain ⟨k,st,n⟩ := u.audit.original i
  have total : label J S t a x + label J S t a y =
      2*(meet f (ident x) (ident y):ℤ)+2 := by
    rw [n.level_sum,u.times.stamp st];ring
  change realPair f (ident x) (ident y) (meet f (ident x) (ident y)) =
    (label J S t a x,label J S t a y)
  unfold realPair
  by_cases m : listed v (ident x) = true
  · rw [ite_eq_left m,← see _ m]
    exact Prod.ext rfl (by dsimp only;omega)
  rw [ite_eq_right m]
  by_cases l : listed v (ident y) = true
  · rw [ite_eq_left l,← see _ l]
    exact Prod.ext (by dsimp only;omega) rfl
  rw [ite_eq_right l]
  have e := edge r N i
  have z := u.slots _ e (mt (listed_iff u.view).mpr m) (mt (listed_iff u.view).mpr l)
  obtain ⟨hl,hr⟩ := dormant u.audit.core u.audit.blocks x y (by simp [x,y,column])
    z.1 z.2 (u.audit.marked.real _ e)
  rw [u.times.height]
  exact Prod.ext ((u.audit.reads.real _ e).1.unseen hl).symm
    ((u.audit.reads.real _ e).2.unseen hr).symm

end

end NR53.Ordinary.HI.Capture
