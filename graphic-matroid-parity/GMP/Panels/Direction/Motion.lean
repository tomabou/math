import GMP.Panels.Direction.RibbonLaw
import GMP.Refresh.Wave

/-! **Change of coordinates for a cut.** A short surviving row, plus standard
rows in newly used blocks of no greater level, determines the new cut up to
a single global constant. Retain all coefficients as actual labels. -/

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



def Below (h : FrozenChart G s t k a) (r : Row n m) :=
  ∀ J d, ¬ h.High J d r

theorem below_low (lo : h.Low J i r) : Below h r :=
  fun _ _ hi => hi.2.2 lo.2.2

theorem below_root {z : h.roots} (read : h.unpack r = some (.inl z)) :
    Below h r := by
  rintro _ _ ⟨⟨u,a,_⟩,_⟩
  rw [read] at a
  cases a

theorem below_direct (ok : h.readyAt (.inr p) 1 false) :
    Below h (h.loc (.inr p) 1 false none) := by
  rintro J _ ⟨⟨u,a,e⟩,_⟩
  rw [h.loc_read ok (q:=none) trivial] at a
  cases a
  contradiction

def Placed (B : h.Bag) (x : Node n m) (r : Row n m) :=
  B.Alive r ∧ h.rank r = h.level x ∧ Below h r ∧
    h.stencil (h.lowerPort (h.token r)) = glyph (h.code x)

theorem place_root {i : Fin n} (free : i ∈ B.free) :
    ∃ r, B.Placed (unitRow m (2*m+n) i) r := by
  let z : h.roots := ⟨i,(mem_sdiff.mp free).1⟩
  have read := h.first_read (.inl z)
  refine ⟨h.position (.inl z) false,source_alive (i:=z) free,?_,below_root read,?_⟩
  · rw [h.rank_of read,h.source_level z.property]
    rfl
  change h.stencil (h.lowerFace (h.position (.inl z) false) false) = _
  rw [lowerFace,read]
  exact stencil_source z.property

theorem place_direct {b : Bool} (ok : h.readyAt (.inr p) 1 false)
    (start : B.Started (.inr p)) (low : h.level (.inl (p.val,b)) ≤ k) :
    ∃ r, B.Placed (.inl (p.val,b)) r := by
  have level := direct_grade ok low
  exact ⟨_,start.direct (level.trans_le low) ok,level,below_direct ok,direct_projection ok low⟩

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



def LowExpansion (h : FrozenChart G s t k a) : Prop :=
  ∀ {J : h.Peak} {x j}, h.scanned J j x → h.present (.inl J) j →
    h.altitude (.inl J) j ≤ k →
    h.stencil (h.lowerPort (h.token (h.loc (.inl J) j false (some x)))) = glyph (h.code x)

theorem place (lib : Valid h L) (eq : LowExpansion h) (links : B.Opened D)
    (short : h.age c ≤ k) (q : B.Deposited D c x) :
    ∃ r, B.Placed x r := by
  rcases partition_label q.here with ⟨J,atJ⟩|⟨major,ext⟩
  · obtain ⟨j,idle,used,sc,ok,le⟩ := interior_case lib q short atJ
    obtain ⟨low,level⟩ := scanned_low sc ok le
    exact ⟨_,(links (.inl J) idle used).low low,level,below_low low,eq sc ok le⟩
  rcases exterior_case q major ext with ⟨i,_,free,rfl⟩|⟨p,b,idle,used,rfl⟩
  · exact place_root free
  exact place_direct (direct_status p used) (links _ idle used) (q.small.trans short)

theorem deposited_polarity (q : B.Deposited D c x) (atR : B.Placed x r) :
    h.polarity (h.lowerPort (h.token r)) = h.polarity c := by
  obtain ⟨z,nz⟩ := Function.ne_iff.mp q.shown
  change glyph (h.code x) z ≠ 0 at nz
  have side := (h.physical.side _ _ (glyph_uses nz)).trans q.side
  rw [← atR.2.2.2] at nz
  exact (h.stencil_side nz).symm.trans side

def Retired (B D : h.Bag) (c : h.Terminal) (r : Row n m) : Prop :=
  B.Alive r ∧ Below h r ∧ h.rank r ≤ h.age c ∧
    h.polarity (h.lowerPort (h.token r)) = h.polarity c ∧
    h.stencil (h.lowerPort (h.token r)) ≠ 0 ∧
    ∃ x, (∃ y ∈ D.U, t.block x = t.block y) ∧
      h.stencil (h.lowerPort (h.token r)) = glyph (h.code x)

theorem record_retired (q : B.Deposited D c x) (atR : B.Placed x r) :
    B.Retired D c r :=
  ⟨atR.1,atR.2.2.1,atR.2.1.trans_le q.small,deposited_polarity q atR,
    atR.2.2.2.symm ▸ q.shown,x,q.active,atR.2.2.2⟩

theorem retire (lib : Valid h L) (eq : LowExpansion h) (links : B.Opened D)
    (short : h.age c ≤ k)
    (rows : Combination (fun E => ∃ x, B.Deposited D c x ∧ E = glyph (h.code x)) C) :
    Combination (fun E => ∃ r, B.Retired D c r ∧ E = h.stencil (h.lowerPort (h.token r))) C := by
  apply rows.map
  rintro E ⟨x,q,eqn⟩
  obtain ⟨r,atR⟩ := place lib eq links short q
  exact ⟨r,record_retired q atR,eqn.trans atR.2.2.2.symm⟩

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



theorem Combination.stroke {P : SignalSpace n m → Prop} (sum : Combination P C)
    (invariant : SignalSpace n m → Prop) (zero : invariant 0)
    (single : ∀ E, P E → invariant E)
    (plus : ∀ U V, invariant U → invariant V → invariant (U+V)) : invariant C := by
  induction sum with
  | zero => exact zero
  | term h => exact single _ h
  | plus _ _ l r => exact plus _ _ l r

def TreeVector (B : h.Bag) (C : SignalSpace n m) : Prop :=
  ∀ x, C x ≠ 0 → B.basisFlag x = true

theorem TreeVector.plus (u : B.TreeVector C) (v : B.TreeVector E) :
    B.TreeVector (C + E) := by
  intro x nz
  by_cases a : C x = 0
  · apply v
    simpa only [Pi.add_apply,a,zero_add] using nz
  exact u _ a

theorem sing {P : (ℕ → Bool) → Prop}
    (sum : Combination (fun E => ∃ r, B.Retired D c r ∧ E = h.stencil (h.lowerPort (h.token r))) C)
    (single : ∀ r, B.Retired D c r →
      B.TreeVector (h.stencil (h.lowerPort (h.token r))) ∧
        P (voice rank (h.stencil (h.lowerPort (h.token r))))) :
    B.TreeVector C ∧ Four.Scene.Sum P (voice rank C) := by
  refine sum.stroke (fun E => B.TreeVector E ∧ Four.Scene.Sum P (voice rank E)) ?_ ?_ ?_
  · rw [voice_zero]
    exact ⟨fun _ nz => (nz rfl).elim,.constant false⟩
  · rintro E ⟨r,l,rfl⟩
    exact ⟨(single r l).1,.basic (single r l).2⟩
  rintro U V ⟨u,su⟩ ⟨v,sv⟩
  rw [voice_add]
  exact ⟨u.plus v,.add su sv⟩

theorem move_cut {rank' : ℕ → ℕ} {P : (ℕ → Bool) → Prop}
    (lib : Valid h L) (eq : LowExpansion h) (Y : (B.view false).Day Z)
    (old : Tour.Realizes G B.activeAt rot rank)
    (today : Tour.Realizes G (B.next Y).activeAt rot rank')
    (rest : (B.next Y).AtRest c) (short : h.age c ≤ k)
    (oldTree : B.TreeVector (h.stencil c)) (newTree : (B.next Y).TreeVector (h.stencil c))
    (single : ∀ r, B.Retired (B.next Y) c r →
      B.TreeVector (h.stencil (h.lowerPort (h.token r))) ∧
        P (voice rank (h.stencil (h.lowerPort (h.token r))))) :
    ∃ g, Four.Scene.Sum P g ∧
      voice rank' (h.stencil c) = Four.Scene.add (voice rank (h.stencil c)) g := by
  obtain ⟨C,rows,e⟩ := transfer_day lib Y rest
  obtain ⟨tree,song⟩ := sing (retire lib eq (Opened.today Y) short rows) single
  obtain ⟨b,same⟩ := B.voice_move old today (oldTree.plus tree) newTree fun x _ => congrFun e x
  refine ⟨_,.add song (.constant b),?_⟩
  rw [same,voice_add]
  funext i
  exact Bool.xor_assoc _ _ _

end GMP.Panels.FrozenChart.Bag
