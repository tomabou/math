import GMP.Panels.Direction.Overt
import GMP.Common.Roll
import GMP.Plugs.Ports

/-! A newly present low-level label comes from a touched shell, a selected exterior
pair, or a consumed source. Identify its original geometric support. -/

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem occupied_crest (q : B.Deposited D c x) (atJ : t.block x = h.bud J.val) :
    0 < D.count (.inl J) := by
  obtain ⟨y,hy,e⟩ := q.active
  exact hits_peak hy (e.symm.trans atJ)

theorem live_interior (lib : Valid h L) (mx : x ∈ h.members J.val)
    (shown : glyph (h.code x) ≠ 0) :
    ∃ j, 0 < j ∧ h.scanned J j x := by
  have active : (h.code x).1 ≠ none := by
    intro first
    have second : (h.code x).2 = none := by
      cases eq : (h.code x).2 with
      | none => rfl
      | some y => exact ((h.codeForest lib.lineage).paired eq).2 first |>.elim
    exact shown (funext fun y => by simp [glyph,first,second])
  have hi := h.peak J
  have label := h.direct_listed lib.lineage hi.1.1 mx active
  have low := (h.range hi.1.1 mx).2.1
  have sc : h.scanned J (h.level x - h.base J.val) x := ⟨mx,label,(Nat.add_sub_of_le low).symm⟩
  refine ⟨_,?_,sc⟩
  obtain ⟨atp,_,hit⟩ := h.projection (h.visible_iff.mp (h.source_weight sc)).1
  obtain ⟨here,_,paired⟩ := Pf.exposed hit
  have used : h.used (h.active J.val x) J.val :=
    not_not.mp (fun off => h.untipped label (h.empty_tip hi.1 off here paired))
  rw [used_iff] at used
  have positive : h.base J.val < h.target J.val (h.active J.val x) :=
    h.used_iff.mpr used
  omega

theorem interior_case (lib : Valid h L) (q : B.Deposited D c x)
    (short : h.age c ≤ k) (atJ : t.block x = h.bud J.val) :
    ∃ j, B.count (.inl J) = 0 ∧ 0 < D.count (.inl J) ∧ h.scanned J j x ∧
      h.present (.inl J) j ∧ h.altitude (.inl J) j ≤ k := by
  have used := occupied_crest q atJ
  have low := q.small.trans short
  have mx : x ∈ h.members J.val := by
    rcases (h.in_block (h.peak J)).mp atJ with mx|eq
    · exact mx
    have b := h.start_le (h.peak J)
    rw [eq,h.bud_level (h.peak J)] at low
    omega
  obtain ⟨j,pos,sc⟩ := live_interior lib mx q.shown
  refine ⟨j,q.live.2 J atJ,used,sc,
    ⟨(D.count_live used).1,pos,h.scan_bound sc⟩,?_⟩
  rw [altitude,h.peak_birth]
  exact sc.2.2.ge.trans low
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem exterior_case (q : B.Deposited D c x)
    (major : h.major x) (ext : h.ExteriorPosition x) :
    (∃ z ∈ D.spent, z ∈ B.free ∧ x = unitRow m (2*m+n) z) ∨
    ∃ (p : h.Loose) (b : Bool), B.count (.inr p) = 0 ∧ 0 < D.count (.inr p) ∧
      x = .inl (p.val,b) := by
  have mem := (D.W_iff.mp q.here).resolve_right (fun aux => h.major_dummy aux major)
  rcases mem_union.mp mem with l|r
  · obtain ⟨i,hi,b,rfl⟩ := h.original_iff.mp l
    have free : i ∈ h.loose := by
      rw [h.loose_iff]
      rintro ⟨j,hj,mj⟩
      exact ext _ hj ((h.mem_pair hj i b).mp mj)
    let p : h.Loose := ⟨i,free⟩
    have no : i ∉ B.proposal :=
      fun mi => q.live.1 (mem_union_left _ (h.original_iff.mpr ⟨_,mi,b,rfl⟩))
    exact .inr ⟨p,b,Nat.eq_zero_of_not_pos (fun a => no ((B.direct_used p).mp a)),
      (D.direct_used p).mpr hi,rfl⟩
  obtain ⟨z,mz,rfl⟩ := mem_image.mp r
  exact .inl ⟨z,mz,mem_sdiff.mpr ⟨D.sub mz,fun on =>
    q.live.1 (mem_union_right _ (mem_image.mpr ⟨_,on,rfl⟩))⟩,rfl⟩

theorem direct_status (p : h.Loose) (used : 0 < D.count (.inr p)) :
    h.readyAt (.inr p) 1 false := by
  have live := D.count_live used
  exact ⟨⟨live.1,by decide,le_rfl⟩,by simp⟩

theorem direct_grade {b : Bool}
    (live : h.readyAt (.inr p) 1 false)
    (short : h.level (.inl (p.val,b)) ≤ k) :
    h.rank (h.loc (.inr p) 1 false none) = h.level (.inl (p.val,b)) := by
  rw [h.loc_rank live (q := none) trivial,indexLevel,h.direct_incoming,
    altitude,h.direct_end]
  have add := h.direct_total p
  cases b <;> omega
end GMP.Panels.FrozenChart.Bag

namespace GMP.Panels.FrozenChart.Bag

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.Commit GMP.Trail GMP.Shell.Meta GMP.Refresh
open UMP.HI UMP.HI.Config UMP.HI.Reverse Finset
open scoped Classical Matrix symmDiff

variable {n m k i j d : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B D : h.Bag} {x y z : Node n m}
  {C E : SignalSpace n m} {r w : Row n m} {Z : Positions (Row n m)}
  {L : Library} {c c₁ c₂ : h.Terminal} {J K : h.Peak} {g : h.Group}
  {p : h.Loose} {q : Option (Node n m)} {u : h.Draft}
  {rot rank : ℕ → ℕ}


theorem atom_image (h : FrozenChart G s t k a) (x : Node n m) :
    h.coefficients (atom x) = glyph (h.code x) := by
  funext y
  simp [coefficients,atom]

theorem stencil_source {i : Fin n} (z : i ∈ h.roots) :
    h.stencil (h.supply i) = glyph (h.code (unitRow m (2*m+n) i)) := by
  have ok : h.ports.allowed (.inr (.inr i)) (unitRow m (2*m+n) i) :=
    ⟨h.source_level z,rfl⟩
  have eqn : h.ordinarySignal (h.supply i) = atom (unitRow m (2*m+n) i) :=
    h.vector_atom rfl ok
  rw [stencil,eqn,atom_image]

theorem stencil_first (h : FrozenChart G s t k a) (g : h.Group) :
    h.stencil (h.inlet g 1) = glyph (h.code (h.first g)) := by
  have eqn : h.ordinarySignal (h.inlet g 1) = atom (h.first g) :=
    h.vector_atom rfl (h.first_allowed g)
  rw [stencil,eqn,atom_image]

theorem stencil_direct (h : FrozenChart G s t k a) (p : h.Loose) :
    h.stencil (h.outlet (.inr p) 1 (h.directVector p)) =
      glyph (h.code (.inl (p.val,true))) := by
  have len : h.lengths univ (.inr p) = 1 := by simp [h.loose_length]
  have pos : 0 < h.lengths univ (.inr p) := by omega
  have hit : h.last (.inr p) univ (.inl (p.val,true)) ≠ 0 := by simp [last,atom]
  have ok := h.last_allowed pos hit 0
  rw [len] at ok
  have gate : h.gate (.inr p) 1 (.inl (p.val,true)) := ok
  have eqn : h.ordinarySignal (h.outlet (.inr p) 1 (h.directVector p)) =
      h.scale (.inr p) 1 (h.directVector p) :=
    h.scale_apply _ _ _
  rw [stencil,eqn,directVector,h.scaled_atom,ite_eq_left gate,atom_image]

theorem direct_projection {b : Bool} (live : h.readyAt (.inr p) 1 false)
    (short : h.level (.inl (p.val,b)) ≤ k) :
    h.stencil (h.lowerPort (h.token (h.loc (.inr p) 1 false none))) =
      glyph (h.code (.inl (p.val,b))) := by
  change h.stencil (h.lowerFace (h.loc (.inr p) 1 false none) false) = _
  rw [h.lower_at live (q:=none) trivial,south,descending,lowExit,altitude,h.direct_end]
  have eqn := h.direct_total p
  cases b
  · rw [ite_eq_right (by omega)]
    exact stencil_first h (.inr p)
  rw [ite_eq_left ⟨by omega,rfl⟩]
  exact stencil_direct h p
end GMP.Panels.FrozenChart.Bag
