import GMP.Panels.Direction.Inheritance

/-!
# The three safe repairs in a short sweep

The input at a free column is either an exterior unit or the unit
of an unchanged bud. A hidden high exit uses its shell's active
color. Both facts hold of the same tree used by the numerical query.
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


theorem at_exterior (lib : Valid h L) (adm : B.Admitted false c)
    (major : h.major x) (ext : h.ExteriorPosition x) (value : h.stencil c x ≠ 0) :
    h.level x = h.age c := by
  obtain ⟨y,_,hit⟩ := exists_ne_zero_of_sum_ne_zero value
  have nz := left_ne_zero_of_mul hit
  have l := right_ne_zero_of_mul hit
  rcases B.signal_area adm.unused nz with ⟨valid,out,_⟩|⟨K,_,atK⟩
  · rw [h.unaltered lib.lineage valid out] at l
    exact (congrArg h.level (atom_equal l).symm).trans (h.ordinary_data nz).1
  exact (exterior_ne (J:=K) major ext
    ((h.glyph_block lib (glyph_uses l)).symm.trans atK)).elim

theorem free_exterior (lib : Valid h L) (adm : B.Admitted false c)
    (nil : h.terminalShell c = none) (nz : h.stencil c x ≠ 0)
    (small : d ≤ k) (tie : h.age c + d = 2*k+1) : B.Reserved x d := by
  obtain ⟨major,ext,grade⟩ := exterior_unit lib adm nil nz
  intro r ord le
  constructor
  · by_contra no
    have eq := (at_exterior lib ord.admitted major ext no).trans (face_age h r)
    omega
  intro read
  have side := read_parity lib ord read
  rw [adm.side lib nz] at side
  have opp : (config G.matrix s).base x ≠ h.polarity (h.lowerPort (h.token r)) := by
    rw [h.stencil_side nz,adm.unused.polarity_eq,ord.admitted.unused.polarity_eq,face_age]
    exact side
  have cost : h.level x + h.age (h.lowerPort (h.token r)) < 2*k+1 := by
    rw [face_age]; omega
  apply read
  rw [← h.unaltered lib.lineage major ext,face,
    current_preserved lib (.inr ⟨major,ext⟩) (ord.admitted.stable lib) opp cost]
  apply raw_low _ cost
  intro y hit eq
  have diff : (config G.matrix s).base x ≠ (config G.matrix s).base y := by
    rw [(h.ordinary_data hit).2]
    exact opp
  exact diff (congrArg _ (separate_real major ext diff eq))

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


theorem free_bud (lib : Valid h L) (book : Tracks h O) (zero : B.count (.inl J) = 0) :
    ∃ x, glyph (h.code (h.bud J.val)) = atom x ∧ B.Reserved x (h.base J.val) := by
  have hi := h.peak J
  obtain ⟨pend,base⟩ := h.pending hi
  obtain ⟨x,id,own⟩ := book.pending pend
  have use : Physical.Uses (h.code (h.bud J.val)) x := by rw [id,Physical.uses_unit]
  have a : Held h O J x (t.parent (h.bud J.val)) :=
    ⟨own,h.physical.origin _ pend.1 _ use,(h.glyph_block lib use).symm.trans (h.isBlock hi).1⟩
  refine ⟨x,by rw [id,single_bit],?_⟩
  intro r ord lt
  rw [base,← h.labelled (book.discovered own).listed] at lt
  have low := (face_age h r).trans_le ord.low
  have le := (face_age h r).trans_lt lt
  exact ⟨earlier_unused book own ord.admitted.unused low le.le,
    not_not.mpr (a.prior lib book zero (ord.admitted.stable lib) low le)⟩

theorem Line.inside (line : B.Line r w) (mouth : h.Mouth J r) :
    h.rank w = h.base J.val ∧
    h.stencil (h.upperPort (h.token r)) = glyph (h.code (h.bud J.val)) := by
  obtain ⟨on,step,clear,unlatched⟩ := line
  have zero := within_mouth on mouth
  have down : Scene.descends h r := by
    by_contra no
    have hi : h.High J (h.rank w) r := ⟨mouth,step,no⟩
    exact (B.high_gap_s on hi).not_ge (clear J _ hi)
  have lo : h.Low J (h.rank w) r := ⟨mouth,step,down⟩
  have eq : h.rank w = h.base J.val := by
    have hp : h.rank w ≤ B.height J :=
      le_of_not_gt fun lt => unlatched ⟨J,_,lt,lo⟩
    rw [height,zero,add_zero] at hp
    exact Nat.le_antisymm hp (low_min lo)
  obtain ⟨u,read,grp,lev,_⟩ := h.low_labels lo
  have e := Scene.top_inlet (e:=h.token r) read down
  rw [e,grp,show u.step = 1 by omega,stencil_first]
  exact ⟨eq,rfl⟩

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


theorem upper_admitted (on : B.sense false r) (pos : 0 < h.rank r) :
    B.Admitted false (h.upperPort (h.token r)) :=
  B.admit_socket (e:=h.token r) rfl on false (fun _ => pos)

theorem point_signal (one : h.OnePoint C) (nz : C ≠ 0) : ∃ x, C = atom x := by
  obtain ⟨i,m,rfl⟩ := one
  rcases m with rfl|⟨x,eq,_⟩
  · exact (nz unit_nil).elim
  exact ⟨x,by rw [←eq,unit_num]⟩

theorem bare_point (lib : Valid h L) (pos : 0 < h.rank r) (nil : h.crest r = 0) :
    h.OnePoint (h.stencil (h.upperPort (h.token r))) := by
  obtain ⟨u,read⟩ := h.unpack_draft pos
  by_cases lo : Scene.descends h r
  · rw [Scene.top_inlet (e:=h.token r) read lo]
    exact h.entry_point lib.lineage _ _
  rw [Scene.top_outlet (e:=h.token r) read lo]
  have tag := h.crest_at read
  rw [nil] at tag
  cases name : u.group with
  | inl J =>
    rw [name] at tag
    exact ((h.id_pos J).ne tag).elim
  | inr p => exact h.loose_point lib.lineage _ _

theorem Line.single (q : B.Line r w) (lib : Valid h L) (book : Tracks h O)
    (test : B.Tested w) (nz : h.stencil (h.upperPort (h.token r)) ≠ 0) :
    ∃ x : B.Sprig, h.stencil (h.upperPort (h.token r)) = atom x.val ∧ B.Reserved x.val (h.rank w) := by
  have pos : 0 < h.rank r := by rw [q.2.1]; omega
  have adm := upper_admitted q.1 pos
  have small := test.2.1
  have tie : h.age (h.upperPort (h.token r)) + h.rank w = 2*k+1 := by
    have sum := h.upper_age pos false
    change h.age (h.upper r false) + _ = _
    have := q.2.1
    omega
  have aux : ∃ x, h.stencil (h.upperPort (h.token r)) = atom x ∧ B.Reserved x (h.rank w) := by
    rcases Nat.eq_zero_or_pos (h.crest r) with zero|occupied
    · obtain ⟨x,e⟩ := point_signal (bare_point lib pos zero) nz
      have nil : h.terminalShell (h.upperPort (h.token r)) = none := by
        by_contra ne
        obtain ⟨J,name⟩ := Option.ne_none_iff_exists'.mp ne
        have tag := (h.crest_iff (B.known q.1)).mpr (socket_mouth (b:=false) name)
        exact (h.id_pos J).ne (zero.symm.trans tag)
      exact ⟨x,e,free_exterior lib adm nil (by rw [e]; simp [atom]) small tie⟩
    obtain ⟨J,atJ,_⟩ := h.mouth_of_crest (B.known q.1) occupied
    obtain ⟨grade,code⟩ := q.inside atJ
    rw [grade,code]
    exact free_bud lib book (within_mouth q.1 atJ)
  obtain ⟨x,ident,free⟩ := aux
  have odd := test.2.2.2
  have ev : h.age (h.upperPort (h.token r)) % 2 = 0 := by omega
  have mark := adm.side lib (x:=x) (by rw [ident]; simp [atom])
  rw [ev,decide_eq_true rfl] at mark
  exact ⟨⟨x,mark⟩,ident,free⟩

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
namespace Evidence

variable {e : Evidence h S} {day : Tour.Realizes G B.activeAt rot rank}
  {A U : B.TreeSpot} {p₀ p₁ : B.PathSpot} {x₀ x₁ : B.Sprig} {tag : Four.Pattern}
  {d₀ : ℕ} {f g₀ : ℕ → Bool}

open GMP.Four



theorem degree (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank) (y : B.PathSpot) :
    (e.picture day).low.level y = h.rank y.val := PathSpot.grade y

theorem silent (nil : h.stencil (h.upperPort (h.token r)) = 0) :
    (e.picture day).Excludes p₀ (h.beam rank r) := by
  rw [beam,nil,voice_zero]
  exact fun _ bad => bad false rfl

theorem single (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y : B.PathSpot) (line : B.Line r y.val)
    (nz : h.stencil (h.upperPort (h.token r)) ≠ 0) :
    ∃ x : B.Sprig, h.stencil (h.upperPort (h.token r)) = atom x.val ∧
      (e.picture day).Free ((e.picture day).low.level y) x ∧
      h.beam rank r = (e.picture day).T.side x := by
  obtain ⟨x,signal,prior⟩ := line.single e.lib e.book y.property.1 nz
  refine ⟨x,signal,?_,?_⟩
  · rw [e.degree]
    exact e.free day (PathSpot.ord y).low prior
  rw [beam,signal]
  exact (B.branch_signal day x).symm

theorem one (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y : B.PathSpot) (line : B.Line r y.val) :
    (e.picture day).Excludes y (h.beam rank r) := by
  by_cases nil : h.stencil (h.upperPort (h.token r)) = 0
  · exact silent nil
  obtain ⟨x,_,safe,value⟩ := e.single day y line nil
  rw [value]
  exact Four.Scene.single (e.sound day) safe

theorem contact (e : Evidence h S) (line : B.Line r p₀.val)
    (same : h.rank p₁.val = h.rank p₀.val)
    (hit : (B.view false).virtual.A r p₁.val ≠ 0) :
    h.stencil (h.upperPort (h.token r)) ⬝ᵥ B.current *ᵥ face h p₁.val ≠ 0 := by
  obtain ⟨on,step,clear,open₀⟩ := line
  have ord := PathSpot.ord p₁
  have level := step.trans (congrArg Nat.succ same.symm)
  rw [B.material e.lib on ord.on level ord.plain open₀
    (B.separate on ord.on level ord.plain open₀ clear)] at hit
  exact hit

end Evidence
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
namespace Evidence

variable {e : Evidence h S} {day : Tour.Realizes G B.activeAt rot rank}
  {A U : B.TreeSpot} {p₀ p₁ : B.PathSpot} {x₀ x₁ : B.Sprig} {tag : Four.Pattern}
  {d₀ : ℕ} {f g₀ : ℕ → Bool}

open GMP.Four



theorem doubleRead (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y z : B.PathSpot) (line : B.Line r y.val)
    (same : h.rank z.val = h.rank y.val)
    (first : (B.view false).virtual.A r y.val ≠ 0)
    (second : (B.view false).virtual.A r z.val ≠ 0) :
    ∃ x : B.Sprig, (e.picture day).Free ((e.picture day).low.level y) x ∧
      (e.picture day).reads x y ∧ (e.picture day).reads x z ∧
      h.beam rank r = (e.picture day).T.side x := by
  have hit := e.contact (p₀:=y) (p₁:=y) line rfl first
  have nz : h.stencil (h.upperPort (h.token r)) ≠ 0 :=
    fun nil => hit (by rw [nil,zero_dotProduct])
  obtain ⟨x,eq,free,value⟩ := e.single day y line nz
  have both := e.contact (p₀:=y) (p₁:=z) line same second
  rw [eq] at hit both
  exact ⟨x,free,(e.listens day x y).mpr hit,(e.listens day x z).mpr both,value⟩

theorem two (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y z : B.PathSpot) (line : B.Line r y.val) (line' : B.Line w y.val)
    (same : h.rank z.val = h.rank y.val) (diff : B.tint z.val ≠ B.tint y.val)
    (l : (B.view false).virtual.A r y.val ≠ 0)
    (r₁ : (B.view false).virtual.A w y.val ≠ 0)
    (l' : (B.view false).virtual.A r z.val ≠ 0)
    (r₂ : (B.view false).virtual.A w z.val ≠ 0) :
    (e.picture day).Excludes y (Four.Scene.add (h.beam rank r) (h.beam rank w)) := by
  obtain ⟨x,fx,a,b,g⟩ := e.doubleRead day y z line same l l'
  obtain ⟨v,fv,c,t,u⟩ := e.doubleRead day y z line' same r₁ r₂
  have pair : (e.picture day).Two y x v := ⟨fx,fv,a,c⟩
  have eq : (e.picture day).low.level z = (e.picture day).low.level y := by
    rw [e.degree,e.degree,same]
  have value : Four.Scene.add ((e.picture day).T.side x) ((e.picture day).T.side v) =
      (Support.pair x v).bit (e.picture day).T := by funext i; rfl
  rw [g,u,value]
  intro p ok
  exact Four.Scene.comparison (e.sound day) pair eq b t diff ok

end Evidence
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
namespace Evidence

variable {e : Evidence h S} {day : Tour.Realizes G B.activeAt rot rank}
  {A U : B.TreeSpot} {p₀ p₁ : B.PathSpot} {x₀ x₁ : B.Sprig} {tag : Four.Pattern}
  {d₀ : ℕ} {f g₀ : ℕ → Bool}

open GMP.Four



theorem hidden (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank)
    (y z : B.PathSpot) (on : B.sense false r) (forced : B.forced r w)
    (step : h.rank r = h.rank y.val + 1)
    (hit : (B.view false).virtual.A w z.val ≠ 0)
    (diff : B.tint z.val ≠ B.tint y.val) :
    (e.picture day).Excludes y (h.beam rank r) := by
  by_cases nil : h.stencil (h.upperPort (h.token r)) = 0
  · exact silent nil
  obtain ⟨J,i,gap,high,low⟩ := forced
  have prev := B.locked_support gap low hit
  have start := Alive.from_low z.property.2 prev
  have name := Alive.color_low z.property.2 prev
  have odd := PathSpot.odd y
  have even : h.rank r % 2 = 0 := by omega
  let A := TreeSpot.ofHigh on high start even nil
  have grade : (e.picture day).cuts.level A + (e.picture day).low.level y ≤
      (e.picture day).length := by
    rw [e.degree]
    change h.age (h.upper r false) + h.rank y.val ≤ 2*k+1
    have := h.upper_age (r:=r) (by omega) false
    omega
  have ne : (e.picture day).cuts.color A ≠ (e.picture day).low.color y := by
    change B.tone J ≠ B.tint y.val
    rwa [←name]
  have value : h.beam rank r = (e.picture day).value A := (e.bit day A).symm
  rw [value]
  exact Four.Scene.position (e.sound day) grade ne

theorem screens (e : Evidence h S) (day : Tour.Realizes G B.activeAt rot rank) :
    B.Screens S rank (e.accepted B rank) := by
  constructor
  · intro r y on live line
    exact review (e.one day ⟨y,on,live⟩ line)
  · intro r w y z a b possible line line' l m l' m'
    have level : h.rank y = h.rank z := possible.level
    obtain ⟨ly,lz,diff⟩ := (alive_iff level).mp possible
    exact review (e.two day ⟨y,a,ly⟩ ⟨z,b,lz⟩ line line' level.symm diff.symm l m l' m')
  intro r w y z a b possible on _ forced step hit _ _
  have level : h.rank y = h.rank z := possible.level
  obtain ⟨ly,lz,diff⟩ := (alive_iff level).mp possible
  exact review (e.hidden day ⟨y,a,ly⟩ ⟨z,b,lz⟩ on forced step hit diff.symm)

end Evidence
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


noncomputable def geometrical (lib : Valid h L) (stored : Materialized (k,L,h.pack.1.1) S) :
    h.Geometry S :=
  let e : Evidence h S := ⟨L,lib,stored,(tracks lib).choose,(tracks lib).choose_spec⟩
  { permit := e.accepted
    screens := fun _ _ day => e.screens day
    persist := fun _ _ Y _ old today _ _ ok => Evidence.persists Y old today ok }

end GMP.Panels.FrozenChart.Bag
