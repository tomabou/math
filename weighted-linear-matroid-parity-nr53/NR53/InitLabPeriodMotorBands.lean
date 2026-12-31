import NR53.InitLabPeriodMotorOutcome
import NR53.TieLabMeterAgreement
import NR53.InitLabPeriodMotorLayout

/-! Keep the number of slots fixed while changing prices and deleting live rows. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
namespace Bound
namespace Motor
open Finset Phase Forest Locations
open scoped Classical

section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter

section

def dataAt (s : State) (h : ℕ) : TreeData := (h,s.tree.2)
def sitesAt (s : State) (h : ℕ) := Forest.count (dataAt s h)+1

def chargesAt (s : State) (p : ℕ) := fun i : Fin p => s.fees i.val
def dualAt (s : State) (d h i : ℕ) := readTree d (h,(s.current i).2)

structure Header (s : State) (X : Snapshot d p h) : Prop where
  rows : s.rows = d
  pairs : s.pairs = p
  edges : s.tree.1 = h
  live : ∀ i : Fin d, s.live i.val = true ↔ i ∈ X.live
  dual : readTree d (dataAt s h) = X.dual

structure Waiting (s : State) (X : Snapshot d p h) : Prop extends Header s X where
  retry : s.moving = false
  reset : s.elapsed = 0

variable (a : Header s X)
include a

theorem Header.request_eq :
    s.1 = request d p s.fees (dataAt s h) s.live := by
  rw [← a.rows,← a.pairs,← a.edges]
  rfl

theorem Header.unchanged (q : Y.live = X.live) (r : Y.dual = X.dual) :
    Header s Y :=
  ⟨a.rows,a.pairs,a.edges,q.symm ▸ a.live,a.dual.trans r.symm⟩

theorem Header.initial : dualAt s d h 0 = X.dual := by
  rw [dualAt,State.current_zero]
  exact a.dual

theorem Header.suspend (j : ℕ) : Header (s.suspend j) X :=
  ⟨a.rows,a.pairs,a.edges,a.live,a.dual⟩

end

/-! Recover the mathematical locations and interpret the selected row charges. -/
section
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}

section
variable (a : Header s X)

include a

theorem Header.rebuild (g : X.Ready A c) (full : Completed A K ∅) (n : 0 < X.live.card) :
    ∃ H : Locations d h (sitesAt s h), ForSet d (dataAt s h) X.live H := by
  have eq := g.valid.basis.2
  have eq' := full.2
  rw [Finset.card_empty] at eq'
  exact Forest.layout d (dataAt s h) X.live (a.dual.symm ▸ g.nested)
    (a.dual.symm ▸ g.valid.odd) (a.dual.symm ▸ g.simple) (by omega) n

variable (y : ForSet d (dataAt s h) X.live G)
include y

theorem Header.separate_iff :
    separate s.1 = true ↔ (G.nodes X.live).special X.live.card := by
  rw [a.request_eq]
  exact y.special a.live

theorem Header.selected_iff (i : Fin d) :
    decides s.1 i.val = true ↔ G.site i ∈ G.pick X.live := by
  rw [a.request_eq]
  exact selected y a.live i

end

/-! Bundle the public clock and the true endpoint of a common displacement. -/
structure WidthFrame (s : State) (A : Mat F d p) (c : Fin p → ℤ)
    (X : Snapshot d p h) (G : Locations d h (sitesAt s h)) (f : Fin (sitesAt s h) → ℕ)
    (k : Fin (sitesAt s h)) : Prop extends Header s X where
  fees : chargesAt s p = markedCost c X.marks
  graph : ForSet d (dataAt s h) X.live G
  common : Common G A c X f
  site : k ∈ G.pick X.live
  min : Allowed G X.live f (f k)
  moving : s.moving = true
  before : s.elapsed < f k

theorem Header.launch (a : Header s X) (fees : chargesAt s p = markedCost c X.marks)
    (g : X.Ready A c) (full : Completed A K ∅) (n : 0 < X.live.card)
    (m : s.moving = true) (z : s.elapsed = 0) (q : separate s.1 = false) :
    ∃ G f k, WidthFrame s A c X G f k := by
  obtain ⟨G,y⟩ := a.rebuild g full n
  have v : G.Fits X.dual := by rw [← a.dual]; exact y.fits
  have p : G.Paths X.dual := by rw [← a.dual]; exact y.paths
  obtain ⟨f,l⟩ := all_endpoints v g.coherent g.valid g.exhausted full y.reduced
  obtain ⟨k,r,_,t⟩ := l.minimum y.reduced
  have u := mt (a.separate_iff y).mpr (Bool.eq_false_iff.mp q)
  exact ⟨G,f,k,a,fees,y,⟨g,v,p,y.reduced,l,u⟩,r,t,m,z.trans_lt (l k r).pos⟩

end

end

/-! Widths below every selected endpoint are valid for the same initial tree. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {m p M : ℕ} {a : Mem ℤ} {t : TreeData} {w : Mem Bool}
  {S : Selection m} {G : Locations m t.1 (Forest.count t+1)}
  {f : Fin (Forest.count t+1) → ℕ} {J : Selection p} {A : Mat F m p}
variable (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)

include b v

theorem advance (h : M ≤ clock (request m p a t w)) :
    readTree m (origin (request m p a t w) M) =
      G.move (readTree m t) (G.width S (fun _ => M)) := by
  have c := (clock_iff b v).mp h
  have l := b.capped v M
  have s := l.saturated (fun i y => l.best i y _ le_rfl (c.2 i y))
  exact (b.motion (testBounds m t M w)).trans (congrArg (G.move (readTree m t)) s)

theorem sufficient {c : Fin p → ℤ}
    (lim : G.Maxima A c (readTree m t) J S f)
    (h : ∀ i ∈ G.pick S, M ≤ f i)
    (hu : M ≤ upper m p a t) :
    M ≤ clock (request m p a t w) :=
  (clock_iff b v).mpr ⟨hu,fun k y => ((lim k y).room.mono (h k y)).1⟩

theorem enough
    (lim : G.Maxima A (fun i => a i.val) (readTree m t) J S f)
    (h : ∀ i ∈ G.pick S, M ≤ f i) :
    M ≤ clock (request m p a t w) := by
  obtain ⟨k,y,_⟩ := lim.minimum b.reduced
  exact sufficient b v lim h ((h k y).trans (lim k y).cap)

end

/-! The public clock bounds the true width. Reading the intermediate table yields the exact common movement. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}
variable (r : WidthFrame s A c X G f k)

include r

theorem WidthFrame.cap : f k ≤ clock s.1 := by
  rw [r.toHeader.request_eq]
  apply enough (A:=A) (J:=X.chosen) (f:=f) r.graph r.live _ r.min
  change G.Maxima A (chargesAt s p) (readTree d (dataAt s h)) X.chosen X.live f
  rw [r.fees,r.dual]
  exact r.common.limits

theorem WidthFrame.bound : f k - s.elapsed ≤ s.cutoff := by
  rw [State.cutoff,ite_eq_left r.moving]
  exact Nat.sub_le_sub_right r.cap s.elapsed

theorem WidthFrame.holds (a : i ≤ f k) (J : Selection p) :
    dualAt s d h i = (Stock.Meter.point G X J i).dual := by
  by_cases z : i = 0
  · rw [z,r.toHeader.initial]
    change X.dual = (Stock.Meter.point G X X.chosen 0).dual
    rw [point_zero]
  have v := a.trans r.cap
  rw [r.toHeader.request_eq] at v
  rw [dualAt,State.current,ite_eq_right z,r.toHeader.request_eq]
  change readTree d (origin (request d p s.fees (dataAt s h) s.live) i) =
    G.move X.dual (G.width X.live (fun _ => i))
  rw [advance r.graph r.live v,r.dual]
  rfl

theorem WidthFrame.active (i : Fin d) :
    decides s.1 i.val = true ↔ G.site i ∈ G.pick X.live :=
  r.toHeader.selected_iff r.graph i

end

/-! A vanishing positive edge is charged by exactly one selected incident site. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {m p M : ℕ} {a : Mem ℤ} {t : TreeData} {w : Mem Bool}
  {S : Selection m} {G : Locations m t.1 (Forest.count t+1)}
  {f : Fin (Forest.count t+1) → ℕ} {J : Selection p} {A : Mat F m p}

theorem drop_eq {r e n : ℕ} {D : Prices r e} {H : Locations r e n} {U : Selection r}
    (b : H.Fits D) (i : Fin e) (a : 0 < H.drop (H.width U (fun _ => M)) i) :
    ∃ k ∈ H.pick U, i ∈ H.star k ∧ H.drop (H.width U (fun _ => M)) i = M := by
  let z := H.width U (fun _ => M)
  have h : ∃ k ∈ H.pick U, i ∈ H.star k := by
    by_contra! s
    have y : H.drop z i = 0 := by
      apply sum_eq_zero
      intro k _
      by_cases p : k ∈ H.pick U
      · simp [Locations.toll,s k p]
      simp [Locations.toll,z,Locations.width,p]
    exact a.ne' y
  obtain ⟨k,p,hk⟩ := h
  refine ⟨k,p,hk,?_⟩
  unfold Locations.drop
  rw [sum_eq_single k]
  · simp [Locations.toll,hk,Locations.width,p]
  · intro j _ hj
    by_cases u : j ∈ H.pick U
    · have d := b.proper j k (Sites.sameColor (x:=H.nodes U) (t:=U.card) u p) hj
      have r : i ∉ H.star j := fun e => disjoint_left.mp d e hk
      simp [Locations.toll,r]
    simp [Locations.toll,Locations.width,u]
  simp

theorem exact_edge (b : ForSet m t S G) (v : ∀ i : Fin m, w i.val = true ↔ i ∈ S)
    (g : M ≤ clock (request m p a t w))
    (h : ∃ i, 0 < (readTree m t).len i ∧
      (G.move (readTree m t) (G.width S (fun _ => M))).len i = 0) :
    M = clock (request m p a t w) := by
  obtain ⟨i,hi,y⟩ := h
  have t₀ : 0 < G.drop (G.width S (fun _ => M)) i := by
    simp only [Locations.move] at y
    omega
  obtain ⟨k,p₀,x,d⟩ := drop_eq b.fits i t₀
  have z := ((clock_iff (p:=p) (a:=a) b v).mp le_rfl).2 k p₀ i x
  simp only [Locations.move] at y
  omega

end

/-! Exhaustion before contact and exact coincidence with an edge clock at an exhausted endpoint. -/
section
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ} {Q : I → ℕ}
  {d p h i j u : ℕ} {S : Selection d} {J K : Selection p} {A : Mat F d p}
  {s : State} {b : Reply} {X Y : Snapshot d p h} {c : Fin p → ℤ}
open Snapshot Stock.Meter
variable {G : Locations d h (sitesAt s h)} {f : Fin (sitesAt s h) → ℕ}
  {k : Fin (sitesAt s h)}

section
variable (r : WidthFrame s A c X G f k)

include r

theorem WidthFrame.last (h : (Stock.Meter.point G X J (f k)).valid A c)
    (done : Exhausted A (markedCost c X.marks) (Stock.Meter.point G X J (f k)).dual J X.live) :
    f k - s.elapsed = s.cutoff := by
  have edge := r.common.edge r.site r.min h done
  have v := r.cap
  rw [r.toHeader.request_eq] at v
  have z : f k = clock s.1 := by
    rw [r.toHeader.request_eq]
    apply exact_edge r.graph r.live v
    rw [r.dual]
    exact edge
  rw [State.cutoff,ite_eq_left r.moving,← z]

theorem WidthFrame.pause (v : s.elapsed+i < f k) :
    WidthFrame (s.suspend i) A c X G f k :=
  ⟨r.toHeader.suspend i,r.fees,r.graph,r.common,r.site,r.min,r.moving,v⟩

theorem WidthFrame.earlier (v : i < f k - s.elapsed)
    (q : (Stock.Meter.point G X J (s.elapsed+i)).valid A c) :
    Exhausted A (markedCost c X.marks) (Stock.Meter.point G X J (s.elapsed+i)).dual J X.live :=
  r.common.interior (r.min.lower (by omega)) q

theorem WidthFrame.step (v : i ≤ f k - s.elapsed)
    (q : (Stock.Meter.point G X J s.elapsed).valid A c) :
    Prepared A c (Stock.Meter.point G X J (s.elapsed+i)) ∧
      Prefix A c (Stock.Meter.point G X J s.elapsed) (Stock.Meter.point G X J (s.elapsed+i)) (chargeFor G X.live i) :=
  r.common.segment (r.min.lower (by have := r.before; omega)) q

theorem WidthFrame.amount : s.elapsed + (f k - s.elapsed) = f k :=
  Nat.add_sub_of_le r.before.le

end

/-! Both a first contact and a zero-width retry use the uncompressed arrival prices. -/
structure AtArrival (s : State) (b : Reply) (X : Snapshot d p h) : Prop where
  rows : s.rows = d
  pairs : s.pairs = p
  edges : s.tree.1 = h
  live : ∀ i : Fin d, b.2.2.2 i.val = true ↔ i ∈ X.live
  dual : dualAt s d h (s.elapsed+b.1) = X.dual
  arrived : b.2.1 = true

theorem Waiting.zero (r : Waiting s X) : s.cutoff = 0 := by
  simp [State.cutoff,r.retry]

theorem AtArrival.retry (r : AtArrival s b X) (y : b.2.2.1 = true) :
    Waiting (s.next b) X := by
  rw [State.retry r.arrived y]
  exact ⟨⟨r.rows,r.pairs,(s.arrived_count b).trans r.edges,r.live,r.dual⟩,rfl,rfl⟩

/-! At an exhaustive answer apply the physical simplification and certify the ready snapshot. -/
theorem AtArrival.fold (r : AtArrival s b X) (y : b.2.2.1 = false) :
    ∃ ρ, X.dual.Respects X.live ρ ∧ (X.dual.fold ρ).Simple X.live ∧
      Header (s.next b) (Snapshot.settled X X.chosen X.live (X.dual.fold ρ)) := by
  let t : TreeData := (h,(s.arrivedTree b).2)
  obtain ⟨ρ,g,a,l⟩ := simplify_spec t r.live
  have v : readTree d t = X.dual := r.dual
  rw [v] at a l g
  refine ⟨ρ,a,l,?_⟩
  have z : s.arrivedTree b = t := Prod.ext ((s.arrived_count b).trans r.edges) rfl
  rw [State.finished r.arrived y,z]
  refine ⟨r.rows,r.pairs,rfl,r.live,?_⟩
  change readTree d (h,(simplify s.rows b.2.2.2 t).2) = X.dual.fold ρ
  rw [r.rows]
  exact g

theorem AtArrival.settled (r : AtArrival s b X) (y : b.2.2.1 = false)
    (g : X.Prepared A c)
    (done : Exhausted A (markedCost c X.marks) X.dual X.chosen X.live) :
    ∃ ρ, let Y := Snapshot.settled X X.chosen X.live (X.dual.fold ρ)
      Y.Ready A c ∧ Prefix A c X Y NR53.Counts.zero ∧ Header (s.next b) Y ∧
      Y.vertices ≤ X.dual.live.card+1 := by
  obtain ⟨ρ,a,l,m⟩ := r.fold y
  obtain ⟨v,p⟩ := Stock.Meter.normalize g done a l
  exact ⟨ρ,v,p,m,Nat.add_le_add_right (Prices.no_more X.dual ρ) 1⟩

/-! Interpret the controller with the true live cardinality at the arrival. -/
theorem AtArrival.permit (r : AtArrival s b X) :
    s.permit b u = true ↔ b.2.2.1 = true ∨
      (u^5 ≤ X.live.card ∧ separate (s.next b).1 = false) := by
  rw [State.permit_iff,State.joined r.arrived,r.rows,Forest.tally_eq r.live]

theorem AtArrival.permit_regular (r : AtArrival s b X) (y : b.2.2.1 = false) :
    s.permit b u = true ↔ u^5 ≤ X.live.card ∧ separate (s.next b).1 = false := by
  simp only [r.permit,y,Bool.false_eq_true,false_or]

theorem AtArrival.fresh (r : AtArrival s b X) (y : b.2.2.1 = false) :
    (s.next b).moving = true ∧ (s.next b).elapsed = 0 := by
  rw [State.finished r.arrived y]
  exact ⟨rfl,rfl⟩

theorem Header.special_exit (a : Header s X) (g : X.Ready A c)
    (full : Completed A K ∅) (n : 0 < X.live.card) (q : separate s.1 = true) :
    ∃ G : Locations d h (sitesAt s h),
      ForSet d (dataAt s h) X.live G ∧ (G.nodes X.live).special X.live.card := by
  obtain ⟨G,t⟩ := a.rebuild g full n
  exact ⟨G,t,(a.separate_iff t).mp q⟩

theorem next_charges (s : State) (b : Reply) (p : ℕ) :
    chargesAt (s.next b) p = chargesAt s p := by
  unfold chargesAt
  rw [(s.same b).2.2]

end

end Motor
end Bound

end NR53.Branched.Rescan.Period
