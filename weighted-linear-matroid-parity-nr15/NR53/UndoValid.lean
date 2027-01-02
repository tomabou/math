import NR53.RidgeRound
import NR53.RidgeSplit
import UMP.HIUndoCoverage

/-! A retained tip that can be adjacent to a deleted bud is found
by an ancestor lookup. No linear scan of the set of all tips is used. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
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

section

def ticket (f : File F) (i : ℕ) := (chart (lastPanel f)).1.2 i
def ancestor (f : File F) (u k : ℕ) := (ticket f (belongs f k u - 1)).1-1

def tips (f : File F) (u : ℕ) := (f.1.1,tab 0 f.1.1 (ancestor f u))

def Splits (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F) (a : ℕ) :=
  ∀ H ∈ cuts J S t a, UMP.Frozen.Chart.TipCut t.dummy H

theorem divides (_h : Tall z d) :
    Splits (pairsAt z.1 z.2) (unitsAt z.1 z.2) (frameAt z (d/2+1)) (d/2) :=
  fun _ m => (tracker (initial z) (Nat.le_add_right _ z.1.rows)).stamped _ _
    (mem_filter.mp m).1

omit [DecidableEq F] in
theorem Mapped.ancestor (m : Mapped J S t a f) (g : Splits J S t a)
    (v : q ∈ t.dummy) (l : H ∈ cuts J S t a) (u : Cross H q) (mem : x ∈ H) :
    q.1 ∈ H ∧ visits (tips f (ident x)) (ident q.1) := by
  obtain ⟨w,o,r,h,b,e⟩ := m.birth H l
  obtain rfl := unique (g H l) r v (fun eq => b (eq.mp h)) u
  rw [← m.height] at w
  refine ⟨h,t.tick H,w,?_⟩
  have a : (ticket f (ident o.2)).1 = ident o.1+1 := (m.view.log.pair _ r).1
  change tab 0 f.1.1 _ _ = _
  rw [tab_in _ _ w,Capture.ancestor,(e x).mp mem,Nat.add_sub_cancel,a,Nat.add_sub_cancel]

omit [DecidableEq F] in
theorem Mapped.near (m : Mapped J S t a f) (g : Splits J S t a)
    (keep : q ∈ keptPairs J S t a) (n : x ≠ q.2)
    {B : Node p r N → Node p r N → F}
    (safe : Protect (cuts J S t a) t.dummy B)
    (hit : Adj B q.1 x) :
    visits (tips f (ident x)) (ident q.1) := by
  obtain ⟨v,H,k,u⟩ := retained_iff_positive.mp keep
  obtain ⟨w,o,p,h,b,_⟩ := m.birth H k
  have eq := unique (g H k) p v (fun e => b (e.mp h)) u
  subst o
  exact (m.ancestor g v k u ((safe.fence H k _ v h _ hit).resolve_right n)).2

theorem fixed_ticket {X : Type} {f : X → File F} {i : X → ℕ}
    (u : Fixed F f) (p : Fixed F i) : Fixed F (fun x => ticket (f x) (i x)) :=
  u.snd.fst.fst.snd.snd.snd.snd.snd.snd.fst.fst.snd.get p

theorem fixed_ancestor {X : Type} {f : X → File F} {i k : X → ℕ}
    (u : Fixed F f) (p : Fixed F i) (q : Fixed F k) :
    Fixed F (fun x => ancestor (f x) (i x) (k x)) :=
  (fixed_ticket u ((fixed_belongs u q p).dec (.num 1))).fst.dec (.num 1)

end

/-! Recover a pivot from its allocation index. The first of its two
cells is the bud precisely when its ticket is present. All lookups refer
to the chart actually returned by the search. -/
section
variable {u₀ : Step2 (Node p r N)} {w : Pin × ℕ}
  {l ys : List (Step2 (Node p r N))}

section

def firstId (f : File F) (k : ℕ) :=
  let b := (lastPanel f).1
  2*plain b + heightOf b + 2*k

def loadPin (f : File F) (k : ℕ) : Pin × ℕ :=
  let i := firstId f k
  let h := !(decide ((ticket f i).1 = 0))
  let b := if h then i else i+1
  let z := ticket f b
  (((z.2.1,z.2.2.1),(b,z.1-1),h),z.2.2.2)

structure Identifies (t : UMP.HI.State (Node p r N) F) (u : Step2 (Node p r N))
    (w : Pin × ℕ) : Prop where
  bud : w.1.2.1.1 = ident u.bud
  tip : w.1.2.1.2 = ident u.tip
  side : w.1.2.2 = u.tipRow
  few : ∀ x, Adj t.A u.tip x → x = u.bud ∨ ident x = w.1.1.2 ∨ ident x = w.2

theorem alloc_suffix {V : Type} {c : Config V} {L Y : List (Step2 V)}
    (alloc : Recorder.Allocated c (L ++ Y)) : Recorder.Allocated c Y := by
  induction L with
  | nil => exact alloc
  | cons b L ih => exact ih alloc.2.2.2

omit [DecidableEq F] in
theorem Mapped.load (m : Mapped J S t a f)
    (alloc : Recorder.Allocated (cfg J S N) (l ++ u₀ :: ys))
    (len : ys.length ≤ N) (mem : (u₀.tip,u₀.bud) ∈ t.dummy) :
    Identifies t u₀ (loadPin f ys.length) := by
  obtain ⟨ub,ut,_,_⟩ := alloc_suffix alloc
  have atId (v : Bool) :
      ident ((cfg J S N).reserve ys.length v) = firstId f ys.length + leg v := by
    simp [firstId,plain,heightOf,m.view.book.dims,ident,cfg,UMP.HI.Reverse.setup,
      Fin.ofNat,Nat.mod_eq_of_lt (Nat.lt_succ_of_le len)]
  have b := (congrArg ident ub).trans (atId _)
  have p := (congrArg ident ut).trans (atId _)
  obtain ⟨a₁,a₂⟩ := m.view.log.pair _ mem
  change (ticket f (ident u₀.bud)).1 = ident u₀.tip+1 at a₁
  change (ticket f (ident u₀.tip)).1 = 0 at a₂
  have h : (!(decide ((ticket f (firstId f ys.length)).1 = 0))) = u₀.tipRow := by
    cases e : u₀.tipRow
    · have ht : ident u₀.tip = firstId f ys.length := by simpa [e,leg] using p
      simp [← ht,a₂]
    · have hb : ident u₀.bud = firstId f ys.length := by simpa [e,leg] using b
      simp [← hb,a₁]
  have j : (if u₀.tipRow then firstId f ys.length else firstId f ys.length+1) =
      ident u₀.bud := by rw [b];cases u₀.tipRow <;> rfl
  simp only [loadPin,h,j,a₁,Nat.add_sub_cancel]
  exact ⟨rfl,rfl,rfl,m.view.log.small _ mem⟩

end

/-! Assemble the scan list for the outer product. The short side
includes all retired basic buds and one entry per possible ancestor time. -/
section

def joint (l r : Ids) : Ids :=
  (l.1+r.1,tab 0 (l.1+r.1) (fun j => if j < l.1 then l.2 j else r.2 (j-l.1)))

def axes (f : File F) (p : Pin) : Ids :=
  if p.2.2 then joint (chart (lastPanel f)).2.2 (tips f p.2.1.1)
  else allNames f.1.2

theorem visits_joint {u v : Ids} {i : ℕ} (h : visits u i ∨ visits v i) :
    visits (joint u v) i := by
  rcases h with ⟨j,w,p⟩|⟨j,w,p⟩
  · have l := w.trans_le (Nat.le_add_right u.1 v.1)
    exact ⟨j,l,by simp only [joint,tab_in _ _ l,ite_eq_left w,p]⟩
  · have l := Nat.add_lt_add_left w u.1
    exact ⟨_,l,by simp only [joint,tab_in _ _ l,ite_eq_right (not_lt.mpr
      (Nat.le_add_right _ _)),Nat.add_sub_cancel_left,p]⟩

theorem short_source {V : Type} {c : Config V} {L : List (Step2 V)} {z : V}
    (h : z ∈ (lanes c L).1) :
    z ∈ c.roots ∨ z ∈ c.input ∨ ∃ d ∈ L, d.bud = z := by
  induction L with
  | nil =>
    have m := List.mem_append.mp (List.mem_filter.mp
      (show z ∈ (c.roots ++ c.input).filter c.base from h)).1
    exact m.imp_right Or.inl
  | cons d l ih =>
    rw [lanes_cons,Lanes.add] at h
    have old : z ∈ (lanes c l).1 ∨ z = d.bud := by
      split at h
      · exact .inl h
      · exact (List.mem_cons.mp h).symm
    rcases old with u|rfl
    · rcases ih u with m|m|⟨b,p,w⟩
      · exact .inl m
      · exact .inr (.inl m)
      · exact .inr (.inr ⟨b,List.mem_cons_of_mem _ p,w⟩)
    · exact .inr (.inr ⟨d,List.mem_cons_self,rfl⟩)

omit [DecidableEq F] in
theorem Mapped.wide (m : Mapped J S t a f) (side : (cfg J S N).base x = true)
    (h : x ∈ (lanes (cfg J S N) ds).1) (mem : Recorder.names ds = t.dummy) :
    visits (chart (lastPanel f)).2.2 (ident x) := by
  apply m.view.wide _ _ side
  rcases short_source h with h|h|⟨d,p,rfl⟩
  · exact .inl h
  · exact .inr (.inl h)
  refine .inr (.inr ⟨(d.tip,d.bud),?_,rfl⟩)
  rw [← mem,Recorder.names,List.mem_toFinset]
  exact List.mem_map.mpr ⟨d,p,rfl⟩

omit [DecidableEq F] in
theorem Mapped.all (m : Mapped J S t a f) (l : w.1.2.2 ≠ true) (x : Node p r N) :
    visits (axes f w.1) (ident x) := by
  have b : ident x < f.1.2 := by rw [m.width];exact size_id x
  rw [axes,ite_eq_right l]
  exact ⟨_,b,by simp [allNames,tab,b]⟩

end

/-! Interface between the scheduler and reverse elimination. The
mathematical pivot list is used for verification only. -/
section
variable {us vs : List (Pivot (Node p r N))}

def drop (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (ds : List (Step2 (Node p r N))) :=
  (ds.map Step2.pivot).filter ((cfg J S N).dropPivot t a)

structure HitFile (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (ds : List (Step2 (Node p r N))) (f : File F) : Prop where
  chart : Mapped J S t a f
  splits : Splits J S t a
  cap : 2*p ≤ N
  trace : ∃ (A : Mat F r p) (h : UMP.Augment.Completed A J S)
            (T : UMP.Stored.Packed F J S) (k : ℕ) (x y : Node p r N),
    UMP.Stored.unpack T = fundamental h ∧ (scheduleLog T N k).1 = .hit (t,ds) a x y

namespace HitFile
variable (h : HitFile J S t a ds f)
include h

theorem order :
    ds.length ≤ 2*p ∧ ds.length = t.used ∧ Recorder.names ds = t.dummy ∧
      Recorder.Allocated (cfg J S N) ds := by
  obtain ⟨A,e,T,k,x,y,g,m⟩ := h.trace
  obtain ⟨_,size,r,_⟩ := scheduleLog_terminal e g h.cap (k := k) (t := t) (ds := ds)
    (by rw [m];rfl)
  exact ⟨size,r.length,r.pairs,r.order⟩

theorem member (w : u₀ ∈ ds) : (u₀.tip,u₀.bud) ∈ t.dummy := by
  rw [← h.order.2.2.1,Recorder.names,List.mem_toFinset]
  exact List.mem_map.mpr ⟨_,w,rfl⟩

theorem ticket_ok (z : ds = l ++ u₀ :: ys) :
    Identifies t u₀ (loadPin f ys.length) := by
  obtain ⟨a,_,_,b⟩ := h.order
  rw [z] at a b
  simp only [List.length_append,List.length_cons] at a
  have := h.cap
  exact h.chart.load b (by omega) (h.member (by rw [z];simp))

theorem undo_small (w₀ : Identifies t u₀ w) (eq : drop J S t a ds = us ++ u₀.pivot :: vs) :
    ∀ x, Adj (Pivot.run t.A us) u₀.tip x →
      x = u₀.bud ∨ ident x = w.1.1.2 ∨ ident x = w.2 := by
  obtain ⟨A,e,T,k,x,y,g,m⟩ := h.trace
  obtain ⟨_,rev,bi⟩ := scheduleLog_undo_protect e g h.cap m eq
  obtain ⟨_,_,fixed,_,_⟩ := undo_prefix bi rev
  rw [tip_pivot] at fixed
  exact fun y adj => w₀.few _ (fixed y adj)

theorem axis (w₀ : Identifies t u₀ w) (u : u₀ ∈ ds)
    (eq : drop J S t a ds = us ++ u₀.pivot :: vs) :
    let B := Pivot.run t.A us
    ∀ z, (if u₀.tipRow then B z u₀.bud else B u₀.bud z) ≠ 0 →
      z = u₀.tip ∨ visits (axes f w.1) (ident z) := by
  intro B z nz
  by_cases ht : u₀.tipRow = true
  case neg => exact .inr (h.chart.all (w := w) (by rw [w₀.side];exact ht) z)
  rw [ite_eq_left ht] at nz
  obtain ⟨A,e,T,k,x,y,g,m⟩ := h.trace
  have con := scheduleLog_contacts e g h.cap m
  have stop : (scheduleLog T N k).1.state = (t,ds) := by rw [m]; rfl
  obtain ⟨safe,rev,bi⟩ := scheduleLog_undo_protect e g h.cap m eq
  obtain ⟨tr,_,_,dead,older⟩ := undo_prefix bi rev
  rw [axes,w₀.side,ite_eq_left ht,w₀.bud]
  rcases (undo_lanes e g h.cap stop us _ _ nz).1 with l|⟨p₀,r,rfl⟩
  · exact .inr (visits_joint (.inl (h.chart.wide (tr _ _ nz).1 l h.order.2.2.1)))
  have adj : Adj B (tip p₀) u₀.bud := .inl nz
  by_cases del : p₀ ∈ drop J S t a ds
  · rw [eq,List.mem_append,List.mem_cons] at del
    rcases del with gone|rfl|late
    · exact (dead p₀ gone _ adj).elim
    · exact .inl (tip_pivot u₀)
    · rw [←bud_pivot u₀] at adj
      exact (older p₀ late adj).elim
  have kept := con.undo_retained r del
  by_cases b : u₀.bud = bud p₀
  · have same := safe.unique _ (h.member u) _ (mem_filter.mp kept).1 b
    exact .inl ((congrArg Prod.fst same).symm)
  exact .inr (visits_joint (.inr (h.chart.near h.splits kept b safe adj)))

end HitFile

end

end

end NR53.Ordinary.HI.Capture
