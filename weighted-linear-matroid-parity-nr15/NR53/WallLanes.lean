import NR53.WallWiring
import NR53.WallSignalCost

/-! Live numerical endpoints inject into the charged contact lists for each child and side. The shared entrance of each child has just one such address. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
open NR53.Shell (addr)
open UMP.Shell.Border

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val
namespace Wiring
variable {d} (w : d.Wiring)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H
variable {x y : d.V} {z : Node d.n d.r d.N ⊕ Node d.n d.r d.N}
    {i j : Fin d.m} {b c q : Bool}

def place (d : Task F) (i : Fin d.m) (b : Bool) : Stream.Address d.n d.r d.N :=
  let p := d.rows.get i
  match p.owner with
  | .inl e => .inl (e,b)
  | .inr K => .inr (K,if b then p.support.map (Prod.mk p.index) else none)

theorem owned (i : Fin d.m) (b : Bool) :
    Stream.group (place d i b) = (d.rows.get i).owner := by
  simp only [place]
  cases (d.rows.get i).owner <;> rfl

theorem live_enter {C : d.W} (e : (d.rows.get i).owner = .inr C)
    (nz : d.unmasked (endAt d i false) z ≠ 0) : (d.rows.get i).index = 1 := by
  have h : (d.rows.get i).enter.value z ≠ 0 := nz
  rw [enter_value,e] at h
  by_contra m
  exact h (by simp [entrance,m,-List.get_eq_getElem])

theorem live_exit {C : d.W} (e : (d.rows.get i).owner = .inr C)
    (nz : d.unmasked (endAt d i true) z ≠ 0) :
    ∃ R, (d.rows.get i).support = some R := by
  apply Option.ne_none_iff_exists'.mp
  intro m
  have h := (table_child d.c d.cut (member i) e).2.2
  rw [m] at h
  have q : (d.rows.get i).exit.value z ≠ 0 := nz
  exact q (by rw [← h];rfl)

theorem located (nz : d.unmasked (endAt d i b) z ≠ 0) (side : Cuts.side z = q) :
    (d.rows.get i).owner ∈ Stream.owners d.s d.Z d.t d.a d.H ∧
    place d i b ∈ Stream.positions d.s d.Z d.t d.a d.prev (d.rows.get i).owner q := by
  cases e : (d.rows.get i).owner with
  | inl r =>
    obtain ⟨m,u⟩ := table_atom d.c d.cut (member i) e
    have k : (Records.atom d.s d.Z d.t d.a r b).value z ≠ 0 := by
      cases b
      · change (d.rows.get i).enter.value z ≠ 0 at nz
        rw [← u] at nz;exact nz
      · change (d.rows.get i).exit.value z ≠ 0 at nz
        rw [← u] at nz;exact nz
    have v : decide (r ∈ d.s) = q :=
      (Stream.axis_side (s := d.s) (Z := d.Z) (a := .inl (r,b)) k).symm.trans side
    exact ⟨Stream.direct.mpr (directPart_iff.mp m),by cases b <;> simp [place,e,Stream.positions,v,-List.get_eq_getElem]⟩
  | inr C =>
    obtain ⟨m,t,p⟩ := table_child d.c d.cut (member i) e
    have ch := (d.order.kid_iff d.J).mp m
    refine ⟨Stream.child.mpr m,?_⟩
    have sp := split_read d.c ch.1
    obtain ⟨lo,hi,op⟩ := mem_ladder.mp t
    cases b
    · have first := live_enter e nz
      have h : (d.rows.get i).enter.value z ≠ 0 := nz
      rw [enter_value,e,first] at h
      have n : (Records.axis (F := F) d.s d.Z (wallBud d.s d.Z d.t d.a C)) z ≠ 0 := by
        by_cases g : (λ₀) ∈ C
        · simp [entrance,g] at h
        · simpa [entrance,g] using h
      simp only [place,e,Stream.positions,Bool.false_eq_true,ite_false]
      exact List.mem_map.mpr ⟨none,mem_contactList_none.mpr
        ⟨lo.trans_le hi,(Stream.axis_side n).symm.trans side⟩,rfl⟩
    · obtain ⟨R,l⟩ := live_exit e nz
      have h : (d.rows.get i).exit.value z ≠ 0 := nz
      rw [l] at p t
      rw [← p] at h
      have v : (d.prev C (d.rows.get i).index).read R z ≠ 0 := h
      have cap := (d.valid C ch).contactList_iff d.c ch.1 sp.1 sp.2.1 sp.2.2
        (b := q) (i := (d.rows.get i).index) (P := R)
      simp only [place,e,l,Stream.positions,ite_true,Option.map_some]
      refine List.mem_map.mpr ⟨_,cap.mpr ⟨t,?_⟩,rfl⟩
      obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
      rw [eq] at v t ⊢
      have a := mem_ladder.mp t
      have on := (mem_options.mp a.2.2)
      exact fun _ hh => ((d.valid C ch).entrySide d.c ch.1 sp.1 sp.2.1 sp.2.2
        (a.2.1.trans (last_le C _)) on hh q).mpr
          (((d.valid C ch).entrySide d.c ch.1 sp.1 sp.2.1 sp.2.2
            (a.2.1.trans (last_le C _)) on v q).mp side)

/-! A charged physical address determines one storage key on all nonzero ports, including duplicated entrances. -/
section
variable {t : Node d.n d.r d.N ⊕ Node d.n d.r d.N}

theorem equal_place (p : d.unmasked (endAt d i b) z ≠ 0)
    (q : d.unmasked (endAt d j c) t ≠ 0) (e : place d i b = place d j c) :
    w.key (endAt d i b) = w.key (endAt d j c) := by
  have s := congrArg Stream.group e
  rw [owned,owned] at s
  cases l : (d.rows.get i).owner with
  | inl a =>
    have r := s.symm.trans l
    have same := (table_atom d.c d.cut (member i) l).2.symm.trans
      (table_atom d.c d.cut (member j) r).2
    have u := List.nodup_iff_injective_get.mp w.distinct same
    have bc : b = c := by simpa only [place,l,r,Sum.inl.injEq,Prod.mk.injEq,true_and] using e
    rw [u,bc]
  | inr C =>
    have r := s.symm.trans l
    simp only [place,l,r,Sum.inr.injEq,Prod.mk.injEq,true_and] at e
    cases b <;> cases c
    · have u := live_enter l p
      have v := live_enter r q
      simp only [endAt,Bool.false_eq_true,ite_false,w.enter,u,v,id,s]
    · obtain ⟨_,h⟩ := live_exit r q
      simp [h,-List.get_eq_getElem] at e
    · obtain ⟨_,h⟩ := live_exit l p
      simp [h,-List.get_eq_getElem] at e
    · obtain ⟨a,ha⟩ := live_exit l p
      obtain ⟨b,hb⟩ := live_exit r q
      simp only [ha,hb,ite_true,Option.map_some,Option.some.injEq,Prod.mk.injEq] at e
      have left := (table_child d.c d.cut (member i) l).2.2
      have right := (table_child d.c d.cut (member j) r).2.2
      rw [ha,e.1,e.2,← hb] at left
      rw [List.nodup_iff_injective_get.mp w.distinct (left.symm.trans right)]

end

end Wiring
end Task

/-! Decode the two lists of active keys and the ownership map. An entry in a compressed list has at least one physical witness. -/
section

namespace Router
variable (a : Router F)

def span := List.range (2*a.m)
def indices (b : Bool) := a.span.filter fun i => activeSide (a.vec i) b
def lane (b : Bool) := ((a.indices b).map (numberAt a)).dedup
def parent := Reel.scatter 0 (numberAt a) (ownerAt a) a.span
def joined := Apart.pairs a.parent (a.lane true) (a.lane false)

theorem lane_size (b : Bool) : (a.lane b).length ≤ 2*a.m := by
  apply (List.dedup_sublist _).length_le.trans
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (List.length_range.le)

theorem unique : a.joined.Nodup :=
  Apart.nd (List.nodup_dedup _) (List.nodup_dedup _) _

end Router

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

namespace Wiring
variable {d} (w : d.Wiring)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H

variable {x y : d.V} {z : Node d.n d.r d.N ⊕ Node d.n d.r d.N}
    {i j : Fin d.m} {b c q : Bool}

theorem at_end (h : k < 2*d.m) : ∃ (i : Fin d.m) (b : Bool), addr (endAt d i b) = k := by
  by_cases p : k < d.m
  · exact ⟨⟨k,p⟩,false,rfl⟩
  · exact ⟨⟨k-d.m,by omega⟩,true,by simp [endAt,addr];omega⟩

theorem within (i : Fin d.m) (b : Bool) : addr (endAt d i b) < 2*d.m := by
  cases b <;> simp [endAt,addr] <;> omega

theorem parent (i : Fin d.m) (b : Bool) :
    w.raw.parent (w.key (endAt d i b)) = w.id i := by
  apply Reel.scatter_get ⟨_,List.mem_range.mpr (within i b),rfl⟩
  intro n h e
  obtain ⟨j,c,rfl⟩ := at_end (d := d) (List.mem_range.mp h)
  exact (w.tag j c).trans (w.same_id e)

theorem lane_mem :
    k ∈ w.raw.lane q ↔ ∃ (i : Fin d.m) (b : Bool) (z : (Δ)),
      w.key (endAt d i b) = k ∧ d.unmasked (endAt d i b) z ≠ 0 ∧ Cuts.side z = q := by
  rw [Router.lane,List.mem_dedup,List.mem_map]
  constructor
  · rintro ⟨n,m,e⟩
    obtain ⟨h,u⟩ := List.mem_filter.mp m
    obtain ⟨i,b,rfl⟩ := at_end (d := d) (List.mem_range.mp h)
    obtain ⟨z,f⟩ := ((w.coordinate _).active q).mp u
    exact ⟨i,b,z,e,f⟩
  · rintro ⟨i,b,z,rfl,p,e⟩
    exact ⟨_,List.mem_filter.mpr ⟨List.mem_range.mpr (within i b),
      ((w.coordinate _).active q).mpr ⟨z,p,e⟩⟩,rfl⟩

theorem connected {z' : (Δ)} (p : d.unmasked (endAt d i b) z ≠ 0)
    (l : Cuts.side z = true) (r : d.unmasked (endAt d j c) z' ≠ 0)
    (f : Cuts.side z' = false) (ne : (d.rows.get i).owner ≠ (d.rows.get j).owner) :
    (w.key (endAt d i b),w.key (endAt d j c)) ∈ w.raw.joined := by
  apply Apart.mem.mpr
  exact ⟨w.lane_mem.mpr ⟨_,_,_,rfl,p,l⟩,w.lane_mem.mpr ⟨_,_,_,rfl,r,f⟩,
    by dsimp;rw [w.parent,w.parent];exact fun e => ne (w.owner_eq e)⟩

end Wiring

end Task

end

/-! Every pair emitted across owner classes can be charged to a different physical contact, even when several records share an entrance. -/
namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val
namespace Wiring
variable {d} (w : d.Wiring)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H
variable {x y : d.V} {z : Node d.n d.r d.N ⊕ Node d.n d.r d.N}
    {i j : Fin d.m} {b c q : Bool}

abbrev site (d : Task F) := Stream.Address d.n d.r d.N

def atSite (a : site d) (k : ℕ) :=
  ∃ (i : Fin d.m) (b : Bool) (z : (Δ)), d.unmasked (endAt d i b) z ≠ 0 ∧
    place d i b = a ∧ w.key (endAt d i b) = k

open Classical in
def codeAt (a : site d) :=
  if h : ∃ k, w.atSite a k then h.choose else 0

theorem represents (u : d.unmasked (endAt d i b) z ≠ 0) :
    w.codeAt (place d i b) = w.key (endAt d i b) := by
  have h : ∃ k, w.atSite (place d i b) k := ⟨_,_,_,_,u,rfl,rfl⟩
  rw [codeAt,dite_eq_left h]
  obtain ⟨j,c,t,g,e,v⟩ := h.choose_spec
  exact v.symm.trans (w.equal_place g u e)

def entries (d : Task F) := Stream.cells d.s d.Z d.t d.a d.H d.prev
def extent (d : Task F) := (wallCells d.s d.Z d.t d.a d.H).card

theorem accounted :
    w.raw.joined ⊆ (entries d).map (Prod.map w.codeAt w.codeAt) := by
  rintro ⟨x,y⟩ m
  obtain ⟨l,r,ne⟩ := Apart.mem.mp m
  obtain ⟨i,b,z,e,h,s⟩ := w.lane_mem.mp l
  obtain ⟨j,c,t,f,g,u⟩ := w.lane_mem.mp r
  obtain ⟨p,q⟩ := located h s
  obtain ⟨a,v⟩ := located g u
  apply List.mem_map.mpr
  refine ⟨(place d i b,place d j c),Stream.mem_cells.mpr ?_,?_⟩
  · simp only [owned]
    refine ⟨p,a,?_,q,v⟩
    intro k
    exact ne ((congrArg w.raw.parent e.symm).trans ((w.parent i b).trans
      ((congrArg w.t.key k).trans ((w.parent j c).symm.trans (congrArg w.raw.parent f)))))
  · exact Prod.ext ((w.represents h).trans e) ((w.represents g).trans f)

theorem volume : w.raw.joined.length ≤ 25*Wiring.extent d := by
  have k := w.raw.unique.length_le_of_subset w.accounted
  rw [List.length_map] at k
  exact k.trans (Stream.cells_le d.c d.good d.bound d.hit d.cut d.valid)

include w in
theorem length_bound : d.m ≤ 5*d.cap :=
  (w.distinct.length_le_of_subset d.inside).trans
    (d.valid.table_length_le d.c d.good d.bound d.hit d.cut)

end Wiring
end Task

/-! In addition to the cross-owner entries, include one star and one possible private wire per exit. Both directions are stored once. -/
namespace Router
variable (a : Router F) {i j : ℕ}

abbrev Arc := NR53.Topology.Arc
def roots := a.span.map (fun i => (2,numberAt a i))
def wires := (List.range a.m).map (fun i => (4*i+1,nextAt a i))
def half : List Arc := a.joined ++ a.roots ++ a.wires
def both := a.half ++ a.half.map Prod.swap
def arcs := a.both.dedup

theorem mem {x y : ℕ} : (x,y) ∈ a.arcs ↔ (x,y) ∈ a.half ∨ (y,x) ∈ a.half := by
  simp [arcs,both]

theorem swap {x y : ℕ} (h : (x,y) ∈ a.arcs) : (y,x) ∈ a.arcs :=
  a.mem.mpr (a.mem.mp h).symm

theorem from_pair {x y : ℕ} (h : (x,y) ∈ a.joined) : (x,y) ∈ a.arcs :=
  a.mem.mpr (.inl (List.mem_append_left _ (List.mem_append_left _ h)))

theorem from_root (h : i < 2*a.m) : (2,numberAt a i) ∈ a.arcs :=
  a.mem.mpr (.inl (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))))

theorem from_wire (h : i < a.m) : (4*i+1,nextAt a i) ∈ a.arcs :=
  a.mem.mpr (.inl (List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩)))

theorem count : a.both.length = 2*(a.joined.length + 3*a.m) := by
  simp only [both,half,roots,wires,span,List.length_append,List.length_map,List.length_range]
  omega

end Router

end NR53.Ladder.Wall
