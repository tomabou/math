import NR53.RestitchState
import NR53.RestitchFavor

/-! Read a named layer from the same pile writes, transporting its specification along equality of the raw exterior responses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Recover Phys.Reader
open scoped Classical
variable {a : Fin n → Fin p → Prop} {root f g : Fin n → Fin n} {k : Fin n}
  {π q s t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F} {X : Set (Fin n)}
  {α β : Spin.Structure (Fin n)} {P₀ P₁ : FamilyOut F (Fin n)}
  {A : Form F (Fin n → F)}
  {B B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Y : Tagged F (Fin n) (Fin p)} {Q R : Fin n → Tagged F (Fin n) (Fin p)} {b : Bool}

section
variable (u₀ : Station x a tip root o α q P₀ f Q)

include u₀

theorem Station.points (e : (Refill.tag x n).Known o α.zone π q s l j v B)
    (r : StoredAt n x.rows x.blocks o α.zone A) (a : Wedge.Legal q (tones n x.rows) A) :
    (Refill.layer x o f (unnamed Q) q j v A).Points (x.pile n (o+1)) α.zone := by
  have y (i) (m : i ∈ α.zone) := filled e m (u₀.live m).head
  constructor
  · intro i w
    rw [y _ w]
    exact Nat.succ_pos _
  · intro i w
    rw [y _ w]
    exact Pile.previous _ _ _ _ _ _
  · intro i w
    rw [y _ w,Pile.top_add]
    rfl
  · intro i w
    rw [y _ w,Pile.top_add]
    rfl
  · intro i w k z
    rw [y _ w,Pile.top_add]
    exact r.get a (y:=x.data o) rfl rfl w z

theorem Station.inside (h : v j = 1) (allow : Allowed q (tones n x.rows) j v)
    (c : Wedge.Legal q (tones n x.rows) A)
    (b : ∀ i k, α.together i k → A.val (axis F i) (axis F k) = 0)
    (r : Spin.Parallel (Spin.installed P₀ q A j v) (forget Y)) :
    (Refill.layer x o f (unnamed Q) q j v A).Inside (tones n x.rows) j α.zone (forget Y) := by
  refine ⟨u₀.split.inside,fun k w => u₀.split.closed w,?_,?_,?_,?_,?_⟩
  · change offset j v j = 0
    simp [Wedge.offset,Skew.axis,h]
  · exact fun i _ d => allow.coeff i d
  · exact fun i u k w h => b _ _ ((u₀.split.same _ u _ w).mp h)
  · exact fun i _ k _ h => c i k h
  rw [layer_read]
  exact fun w z => (r w z).symm.trans (Replay.switch_raw u₀.raw w z)

end

/-! A decoded ancestor and a broad child with all its rows have linked pivots. This uses the actual priorities of the exchanged dictionary. -/
section
open Skew.Hubs Wedge.Replay
namespace Station
variable (e : Station x a tip root o α q P₀ f Q) (d : Setup x p tip root)
local notation "J" => active α root f
local notation "U" => e.hubs d j v A
local notation "M" => small n x.rows
local notation "σ" => tones n x.rows
local notation "V" => family α root f q j v A
local notation "N" => (fun k : Heads α root f => Q k.val)

include e d

theorem follows (ord : Ordered U J j M) (b : k ∈ centers f α.zone)
    (u : IndexStack.wide k (Reader.part f k))
    (w : Bands.agree (rowBits n x.rows) α.zone (Reader.part f k)) :
    Bands.linked (rowBits n x.rows) k j := by
  let c : Heads α root f := ⟨k,(on b.1).trans b.2⟩
  have m : c ∈ J := b.1
  have eq : {i | (U).ofAxis i = c} = Reader.part f k := e.part_eq d c m
  have y : (U).Broad c := IndexStack.wide_eq.mp (by rw [eq];exact u)
  rw [← paint_eq] at w ⊢
  have t := ord.toLocalized.reuse ord.slim ord.favor ord.grade ord.mono m y ord.clean
    (fun i r z => (show i ∈ {i | (U).ofAxis i = c} from
      eq.symm ▸ w i ((e.mem d (j:=j) (v:=v) (A:=A) i).mp r) z))
  exact t.imp Eq.symm id

theorem tree (ord : Ordered U J j M)
    {h : Fin n → Pile F} (w : ∀ i ∈ α.zone, 0 < (h i).2.1)
    (u : ∀ i ∈ α.zone, Pile.Same (x.pile n o i) (Pile.pop (h i)))
    (g : ∀ i ∈ α.zone, (Pile.top (h i)).2.1 = (f i).val)
    (held : j ∈ α.zone) (size : Phys.binary (rowBits n x.rows) α.zone) :
    Bands.Tree (rowBits n x.rows) h α.zone j := by
  have child (k) (m : (childAt h α.zone k).Nonempty) :
      k ∈ centers f α.zone ∧ childAt h α.zone k = Reader.part f k := by
    obtain ⟨i,y,z⟩ := m
    rw [g _ y] at z
    have r : k ∈ centers f α.zone := (Fin.ext z : f i = k) ▸ e.split.inside _ y
    refine ⟨r,?_⟩
    ext i
    constructor
    · rintro ⟨m,r⟩
      exact Fin.ext ((g i m).symm.trans r)
    intro l
    have y := e.split.closed r l
    exact ⟨y,(g _ y).trans (congrArg Fin.val l)⟩
  refine .more held size w (fun i r => by rw [g i r];exact (f i).isLt) ?_ ?_
  · intro k p
    obtain ⟨r,g⟩ := child k p
    rw [g]
    exact (e.part k r).bands.change (fun i t => Or.inr (u _ (e.split.closed r t)))
  intro k y q
  obtain ⟨i,_,m,_⟩ := (show IndexStack.wide k (childAt h α.zone k) from y)
  have r := child k ⟨i,m⟩
  rw [r.2] at q
  exact e.follows d ord r.1 (by rw [← r.2];exact y) q

end Station
end

end NR53.Branched.Restitch
