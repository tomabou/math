import GMP.Panels.SignalFaces

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

structure Badge (h : FrozenChart G s t k a) where
  row : Row n m
  actual : Bool
  fixed : h.rank row = 0 → actual = false

def token (r : Row n m) : h.Badge := ⟨r,false,fun _ => rfl⟩

def genuineToken (r : Row n m) : h.Badge :=
  ⟨r,decide (0 < h.rank r),fun e => by simp [e]⟩

def naming : Commit.Names (numRows n m) h.Badge := ⟨h.token,h.genuineToken⟩

theorem token_injective : Function.Injective h.token :=
  fun _ _ e => congrArg Badge.row e

theorem basic (low : h.rank r = 0) : h.genuineToken r = h.token r := by
  simp [genuineToken,token,low]

theorem actual (pos : 0 < h.rank r) : (h.genuineToken r).actual = true :=
  decide_eq_true pos

noncomputable def upperPort (a : h.Badge) := h.upper a.row a.actual
noncomputable def lowerPort (a : h.Badge) := h.lowerFace a.row a.actual

structure Scene (h : FrozenChart G s t k a) where
  A : h.Plate
  good : h.Reduced A
  on : Row n m → Prop
  issued : ∀ r, on r → h.allocatedRow r
  forced : Row n m → Row n m → Prop

namespace Scene

variable {h} (P : h.Scene)

noncomputable def entry (r w : h.Badge) :=
  if P.on r.row ∧ P.on w.row ∧ h.rank r.row = h.rank w.row + 1 then
    P.A (h.upperPort r) (h.lowerPort w)
  else 0

theorem focus {r w : h.Badge} (e : P.entry r w ≠ 0) :
    P.on r.row ∧ P.on w.row ∧ h.rank r.row = h.rank w.row + 1 :=
  of_not_not fun bad => e (ite_eq_right bad)

noncomputable def source (r : Row n m) := decide (P.on r ∧ h.rank r = 0)

noncomputable def physical : Board h.Badge where
  level i := h.rank i.row
  source i := P.source i.row
  A := P.entry
  adjacent := fun _ _ e => (P.focus e).2.2
  root i j := h.central i.row j.row
  root_level _ _ e := (h.central_left e).2.2.1.trans (h.central_left e).2.2.2.1.symm
  forced i j := P.forced i.row j.row

def descends (h : FrozenChart G s t k a) (r : Row n m) := (h.word r).entranceHigh = true ∧ second r = false

/-- Supplemental descents compare two ordinary rows below the centre.
The actual list of roots for pivot searches still consists only of
the central records. -/
def supplemental (h : FrozenChart G s t k a) (r : Row n m) :=
  h.rank r ≤ k ∧ ∀ d, h.unpack r = some (.inr d) → ∀ J, d.group = .inl J → descends h r

noncomputable def virtual : Board (Row n m) where
  level := h.rank
  source := P.source
  A i j := P.entry (h.token i) (h.token j)
  adjacent := fun _ _ e => (P.focus e).2.2
  root r w := h.central r w ∨
    supplemental h r ∧ supplemental h w ∧ h.rank r = h.rank w
  root_level _ _ e := e.elim
    (fun p => (h.central_left p).2.2.1.trans (h.central_left p).2.2.2.1.symm)
    (fun p => p.2.2)
  forced := P.forced

theorem restrict : Board.Restriction P.virtual P.physical h.token :=
  ⟨h.token_injective,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩

noncomputable def initial := h.frontOf P.on

theorem keeps (r : Row n m) : P.initial.keep r = true ↔ P.on r := by
  rw [initial,frontOf]
  exact decide_eq_true_iff

theorem source_iff (r : Row n m) : P.source r = true ↔ P.on r ∧ h.rank r = 0 :=
  decide_eq_true_iff

theorem off_up {r : h.Badge} (e : ¬P.on r.row) (w : h.Badge) : P.entry r w = 0 :=
  ite_eq_right (fun c => e c.1)

theorem off_down {w : h.Badge} (e : ¬P.on w.row) (r : h.Badge) : P.entry r w = 0 :=
  ite_eq_right (fun c => e c.2.1)

theorem roots (r : Row n m) (low : P.virtual.level r = 0) :
    P.initial.keep r = P.virtual.source r ∧ P.initial.tint r = r := by
  change h.rank r = 0 at low
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [P.keeps]
    exact (and_iff_left low).symm.trans (P.source_iff r).symm
  have no : h.tied r ≠ true := by
    intro hit
    obtain ⟨_,_,⟨q,m,e,t⟩⟩ := h.shell_at ((h.tied_iff r).mp hit).1
    have u := (congrArg h.rank e).symm.trans (h.loc_rank t m)
    exact (h.index_bounds t.1).1.ne' (u.symm.trans low)
  exact ite_eq_right no

end Scene

end GMP.Panels.FrozenChart

