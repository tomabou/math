import GMP.Panels.Direction.Agreement

/-!
# Colors of physical positions

The support identities hold on both sides of the current tree. In
particular they apply to the true test column at a virtual high exit.
Here a position records the live index whose color it inherits.
-/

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

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


theorem Admitted.side (ok : B.Admitted false c) (lib : Valid h L)
    (nz : h.stencil c x ≠ 0) :
    B.basisFlag x = decide (h.age c % 2 = 0) :=
  (B.lifted_side lib ok.unused (x:=x) (by rw [ok.lifted_stencil lib]; exact nz)).2

theorem read_parity (lib : Valid h L) (ord : B.Ordinary r)
    (hit : B.reads x r) : B.basisFlag x ≠ decide (h.rank r % 2 = 0) := by
  intro eq
  apply hit
  simp only [face,dotProduct,atom,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
  refine sum_eq_zero fun z _ => ?_
  by_cases nil : h.stencil (h.lowerPort (h.token r)) z = 0
  · simp [nil]
  have side := ord.admitted.side lib nil
  rw [face_age] at side
  exact mul_eq_zero_of_left (B.current_same (eq.trans side.symm)) _

/-- Physical positions used in the proof of the geometric exclusion.
A high exit inherits the color of the first step of its shell. -/
structure Pulse (B : h.Bag) where
  row : Row n m
  lower : Bool
  proxy : Row n m
  on : B.sense false row
  ordinary : lower = true → B.Ordinary row ∧ proxy = row
  upper : lower = false → ∃ J i, h.High J i row ∧ B.Started (.inl J) ∧ proxy = firstRow J

namespace Pulse

noncomputable def low (ord : B.Ordinary r) : B.Pulse where
  row := r
  lower := true
  proxy := r
  on := ord.on
  ordinary _ := ⟨ord,rfl⟩
  upper := by simp

noncomputable def high (on : B.sense false r) (hi : h.High J i r) (start : B.Started (.inl J)) :
    B.Pulse where
  row := r
  lower := false
  proxy := firstRow J
  on := on
  ordinary := by simp
  upper _ := ⟨_,_,hi,start,rfl⟩

variable (u : B.Pulse)

noncomputable def port := h.socket u.lower (h.token u.row)
noncomputable def grade := h.age u.port
noncomputable def signal := h.stencil u.port
noncomputable def color := B.tint u.proxy

theorem pos (lo : u.lower = false) : 0 < h.rank u.row := by
  obtain ⟨_,_,up,_⟩ := u.upper lo
  rw [up.2.1]
  exact Nat.succ_pos _

theorem admitted : B.Admitted false u.port :=
  B.admit_socket (e:=h.token u.row) rfl u.on u.lower u.pos

theorem parity : u.grade % 2 = h.rank u.row % 2 := h.age_socket u.pos

theorem flag (lib : Valid h L) (nz : u.signal x ≠ 0) :
    B.basisFlag x = decide (u.grade % 2 = 0) := u.admitted.side lib nz

theorem level (lo : u.lower = true) : u.grade = h.rank u.row := by
  rw [grade,port,lo]
  exact face_age h u.row

theorem above (hi : u.lower = false) : k < u.grade := by
  have sum : u.grade + h.rank u.row = 2*k+2 := by
    rw [grade,port,hi]
    exact h.upper_age (u.pos hi) false
  have := h.rank_bound u.row
  omega

theorem short (lo : u.grade ≤ k) : u.lower = true := by
  cases e : u.lower
  · exact ((u.above e).not_ge lo).elim
  rfl

theorem clan (e : h.crest u.row = h.topID J) :
    B.Started (.inl J) ∧ u.color = B.tone J := by
  cases l : u.lower
  · obtain ⟨K,_,hi,start,a⟩ := u.upper l
    have grp := (h.crest_iff (B.known u.on)).mpr hi.1
    obtain rfl := h.id_inj (e.symm.trans grp)
    exact ⟨start,congrArg B.tint a⟩
  obtain ⟨ord,a⟩ := u.ordinary l
  have lo := ordinary_low u.on ord.plain ((h.crest_iff (B.known u.on)).mp e)
  exact ⟨Alive.from_low ord.live lo,(congrArg B.tint a).trans (ord.color e)⟩

theorem home (e : h.terminalShell u.port = some J) :
    B.Started (.inl J) ∧ u.color = B.tone J :=
  u.clan ((h.crest_iff (B.known u.on)).mpr (socket_mouth e))

end Pulse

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

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


theorem signal_component (nz : h.stencil c x ≠ 0) :
    ∃ y, h.ordinarySignal c y ≠ 0 ∧ Physical.Uses (h.code y) x := by
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  exact ⟨_,left_ne_zero_of_mul hit,glyph_uses (right_ne_zero_of_mul hit)⟩

theorem exterior_unit (lib : Valid h L) (u : B.Admitted false c)
    (nil : h.terminalShell c = none) (nz : h.stencil c x ≠ 0) :
    h.major x ∧ h.ExteriorPosition x ∧ h.level x = h.age c := by
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero nz
  have a := left_ne_zero_of_mul hit
  have z := right_ne_zero_of_mul hit
  rcases B.signal_area u.unused a with ⟨major,ext,_⟩|⟨_,tag,_⟩
  · rw [h.unaltered lib.lineage major ext] at z
    obtain rfl := atom_equal z
    exact ⟨major,ext,(h.ordinary_data a).1⟩
  rw [nil] at tag
  cases tag

theorem block_signal (lib : Valid h L) (on : B.Admitted false c)
    (nz : h.stencil c x ≠ 0) (block : t.block x = h.bud J.val) :
    h.terminalShell c = some J := by
  obtain ⟨_,hit,use⟩ := signal_component nz
  exact at_shell_of_signal on hit ((h.glyph_block lib use).trans block)

def Bare (h : FrozenChart G s t k a) (x : Node n m) (r : Row n m) :=
  (∃ z : h.roots, x = unitRow m (2*m+n) z.val ∧ r = h.position (.inl z) false) ∨
  ∃ p : h.Loose, ∃ b : Bool, x = .inl (p.val,b) ∧ r = h.loc (.inr p) 1 false none

theorem Bare.unique (l : Bare h x r) (m₁ : Bare h x w) : r = w := by
  rcases l with ⟨z,rfl,rfl⟩|⟨p,b,rfl,rfl⟩ <;>
    rcases m₁ with ⟨z',e,rfl⟩|⟨p',b',e,rfl⟩
  · have eq : z = z' := Subtype.ext (by simpa [unitRow] using e)
    rw [eq]
  · cases e
  · cases e
  have eq : p = p' := Subtype.ext (congrArg Prod.fst (Sum.inl.inj e))
  rw [eq]

theorem bare_of (lib : Valid h L) (ord : B.Ordinary r)
    (nil : h.crest r = 0) (nz : face h r x ≠ 0) : Bare h x r := by
  rcases read : h.unpack r with _|z|u
  · exact ((h.unpack_empty.mp read) (B.known ord.on)).elim
  · obtain ⟨print,e⟩ := h.unpack_iff.mp read
    have no : second r = false := Bool.eq_false_iff.mpr fun yes =>
      (Nat.succ_ne_zero k (print yes).symm)
    rw [no] at e
    change h.stencil (h.lowerFace r false) x ≠ 0 at nz
    rw [lowerFace,read] at nz
    change h.stencil (h.supply z.val) x ≠ 0 at nz
    rw [stencil_source z.property,
      h.unaltered (x:=unitRow m (2*m+n) z.val) lib.lineage trivial
        (fun _ hi => h.outside_source hi z.val)] at nz
    exact .inl ⟨z,(atom_equal nz).symm,e.symm⟩
  have no := before_midpoint read ord.low
  obtain ⟨J|p,j,q,pres,exit⟩ := u
  · have eq : h.crest r = h.topID J := h.crest_at read
    exact ((h.id_pos J).ne' (eq.symm.trans nil)).elim
  have step : j = 1 := (Nat.le_antisymm pres.2.2 pres.2.1)
  subst j
  have key : q = none := by cases q <;> trivial
  subst q
  have e := h.at_loc read
  rw [no] at e
  have ok : h.readyAt (.inr p) 1 false := ⟨pres,by simp⟩
  have low := ord.low
  rw [← e,h.loc_rank ok (q:=none) trivial,indexLevel,h.direct_incoming,altitude,h.direct_end] at low
  obtain ⟨b,small⟩ : ∃ b : Bool, h.level (.inl (p.val,b)) ≤ k := by
    rcases min_le_iff.mp low with a|a
    · exact ⟨true,a⟩
    exact ⟨false,a⟩
  rw [← e,face,direct_projection ok small,
    h.unaltered (x:=.inl (p.val,b)) lib.lineage trivial (fun _ hi => h.outside_pair p hi b)] at nz
  exact .inr ⟨p,b,(atom_equal nz).symm,e.symm⟩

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

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


namespace Pulse

variable (u : B.Pulse)

theorem region (hit : h.ordinarySignal u.port y ≠ 0) :
    Named.Region h (h.crest u.row) y := by
  rw [port] at hit
  cases e : u.lower
  · rw [e] at hit
    exact (h.up_mark (B.known u.on) (u.pos e)).region hit
  rw [e] at hit
  exact (h.lo_mark (B.known u.on)).region hit

theorem seen (lib : Valid h L) (nz : u.signal x ≠ 0) :
    Bare h x u.proxy ∨ ∃ J : h.Peak, t.block x = h.bud J.val := by
  by_cases nil : h.crest u.row = 0
  · have lo : u.lower = true := by
      cases e : u.lower
      · obtain ⟨J,_,up,_⟩ := u.upper e
        have eq := (h.crest_iff (B.known u.on)).mpr up.1
        exact ((h.id_pos J).ne' (eq.symm.trans nil)).elim
      rfl
    obtain ⟨ord,a⟩ := u.ordinary lo
    rw [a]
    rw [signal,port,lo] at nz
    exact .inl (bare_of lib ord nil nz)
  obtain ⟨J,_,eq⟩ := h.mouth_of_crest (B.known u.on) (Nat.pos_of_ne_zero nil)
  obtain ⟨y,hit,use⟩ := signal_component nz
  have name := u.region hit
  rw [Named.Region,ite_eq_right nil] at name
  exact .inr ⟨J,(h.glyph_block lib use).symm.trans (Names.injective (name.trans eq))⟩

theorem disjoint (lib : Valid h L) (v : B.Pulse)
    (l : u.signal x ≠ 0) (r : v.signal x ≠ 0) : u.color = v.color := by
  have both (same : ∃ J : h.Peak, t.block x = h.bud J.val) : u.color = v.color := by
    obtain ⟨J,mem⟩ := same
    exact (u.home (block_signal lib u.admitted l (J:=J) mem)).2.trans
      (v.home (block_signal lib v.admitted r (J:=J) mem)).2.symm
  rcases u.seen lib l with a|e
  · rcases v.seen lib r with b|e
    · exact congrArg B.tint (a.unique b)
    exact both e
  exact both e

theorem price (lib : Valid h L) (v : B.Pulse)
    (odd : u.grade % 2 ≠ v.grade % 2)
    (lt : u.grade + v.grade < 2*k+1) (diff : u.color ≠ v.color) :
    u.signal ⬝ᵥ B.current *ᵥ v.signal = 0 := by
  have opp : h.polarity u.port ≠ h.polarity v.port := by
    rw [u.admitted.unused.polarity_eq, v.admitted.unused.polarity_eq]
    unfold grade at odd
    simp only [ne_eq,decide_eq_decide]
    omega
  apply physical_price lib (fun _ => u.admitted.shield) opp _ (v.admitted.stable lib) lt
  intro x y l r e
  rcases B.signal_area u.admitted.unused l with ⟨major,ext,_⟩|⟨J,name,atJ⟩
  · have sides : (config G.matrix s).base x ≠ (config G.matrix s).base y := by
      rw [(h.ordinary_data l).2,(h.ordinary_data r).2]
      exact opp
    exact sides (congrArg _ (separate_real major ext sides e))
  have right := at_shell_of_signal v.admitted r (J:=J) (e.symm.trans atJ)
  exact diff ((u.home name).2.trans (v.home right).2.symm)

end Pulse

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

open Chronicle GMP.Plugs

variable {O : Node n m → Option (Node n m)} {v v₁ v₂ u₁ u₂ : Node n m}
  {b : Bool} {ls : List (Node n m × Node n m)} {S : Plugs.Store}
attribute [local irreducible] pack


def Reserved (B : h.Bag) (x : Node n m) (d : ℕ) :=
  ∀ {r}, B.Ordinary r → h.rank r < d → face h r x = 0 ∧ ¬B.reads x r

theorem Held.reserved (lib : Valid h L) (book : Tracks h O) (a : Held h O J x v)
    (start : B.Started (.inl J)) : B.Reserved x (h.level v) := by
  intro r ord lt
  have low := (face_age h r).trans_le ord.low
  have le := (face_age h r).trans_lt lt
  exact ⟨earlier_unused book a.anchor ord.admitted.unused low le.le,
    not_not.mpr (a.prior lib book start.zero (ord.admitted.stable lib) low le)⟩

noncomputable def floorOf (h : FrozenChart G s t k a) (O : Node n m → Option (Node n m))
    (C : SignalSpace n m) :=
  if p : ∃ v x, O x = some v ∧ C x ≠ 0 then h.level p.choose else 0

theorem common_floor (h : FrozenChart G s t k a) (same : SameOrigin O C)
    (own : O x = some v) (nz : C x ≠ 0) :
    floorOf h O C = h.level v := by
  have p : ∃ v x, O x = some v ∧ C x ≠ 0 := ⟨v,x,own,nz⟩
  rw [floorOf,dite_eq_left p]
  obtain ⟨y,e,l⟩ := p.choose_spec
  exact congrArg h.level (Option.some.inj (e.symm.trans ((same y x l nz).same.trans own)))

namespace Pulse

variable (u : B.Pulse)

structure Two (x y : Node n m) (d : ℕ) : Prop where
  prior : d < u.grade
  low : d ≤ k
  parity : u.grade % 2 ≠ d % 2
  left : B.Reserved x d
  right : B.Reserved y d
  agree : B.Agreement x y d u.color

theorem pair (lib : Valid h L) (book : Tracks h O)
    (ne : x ≠ y) (l : u.signal x ≠ 0) (r : u.signal y ≠ 0) :
    u.Two x y (floorOf h O u.signal) := by
  have same : SameOrigin O u.signal := connected_socket lib book u.on u.lower u.pos
  obtain ⟨v,e,f⟩ := (same x y l r).resolve_left ne
  obtain ⟨J,name,area⟩ := interior_pair lib u.admitted.unused l r ne
  obtain ⟨a,lt,cost⟩ := held lib book e (J:=J) area l
  obtain ⟨b,_⟩ := held lib book f (J:=J) area r
  have low : h.level v ≤ k := by omega
  obtain ⟨start,color⟩ := u.home name
  rw [common_floor h same e l]
  have both := agree lib book a b start low
  refine ⟨lt,low,?_,a.reserved lib book start,b.reserved lib book start,by rw [color]; exact both⟩
  obtain ⟨w,⟨grade,ord,hit⟩,_⟩ := both.both
  have side := read_parity lib ord hit
  intro eq
  exact side (by rw [u.flag lib l,grade,eq])

end Pulse

end GMP.Panels.FrozenChart.Bag
