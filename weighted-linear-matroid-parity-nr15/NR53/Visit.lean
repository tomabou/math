import NR53.Side

/-! Charge each full pass to progress on the small side. A row can
be reached once and issued once. Two distinct groups containing
rows can be identified at most as many times as there are rows. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical

section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} (R : Hubs D H) (S : Finset I) (s t : State F H I)

def State.done (S : Finset I) (s : State F H I) := S.filter s.list.used
def awake := S.filter (fun i => (s.rooms (R.ofAxis i)).live)
def tags := S.image (R.label s.rooms)
def rankAt := (s.done S).card + (R.awake S s).card + (S.card - (R.tags S s).card)
def near (i : I) := ∃ j ∈ S, s.rooms (R.ofAxis i) = s.rooms (R.ofAxis j)
def pending (i : I) := R.permits s.rooms i ∧ ¬s.list.used i

structure Grows : Prop where
  used : ∀ i, s.list.used i → t.list.used i
  live : ∀ k, (s.rooms k).live → (t.rooms k).live
  coarse : ∀ k l, s.rooms k = s.rooms l → t.rooms k = t.rooms l

structure SameRows : Prop where
  used : ∀ i ∈ S, t.list.used i → s.list.used i
  live : ∀ i ∈ S, (t.rooms (R.ofAxis i)).live → (s.rooms (R.ofAxis i)).live
  agree : ∀ i ∈ S, ∀ j ∈ S, t.rooms (R.ofAxis i) = t.rooms (R.ofAxis j) →
    s.rooms (R.ofAxis i) = s.rooms (R.ofAxis j)

theorem rankAt_le : R.rankAt S s ≤ 3 * S.card := by
  have a := card_filter_le S s.list.used
  have b := card_filter_le S (fun i => (s.rooms (R.ofAxis i)).live)
  unfold rankAt State.done awake
  omega

variable {R S s t} {i : I} [Fintype U] {E : R.Resolution}

theorem Grows.count (b : Board E s.rooms) (g : Grows s t) (S : Finset I) :
    R.rankAt S s ≤ R.rankAt S t ∧
    (R.rankAt S s = R.rankAt S t → R.SameRows S s t) := by
  let f := R.label t.rooms
  have q (i : I) : f (R.label s.rooms i) = R.label t.rooms i :=
    congrArg Cell.pin (g.coarse _ _ (b.anchor (R.ofAxis i)))
  have p : (R.tags S s).image f = R.tags S t := by
    rw [tags,image_image]; exact image_congr fun i _ => q i
  have a : s.done S ⊆ t.done S :=
    fun i m => mem_filter.mpr ⟨(mem_filter.mp m).1,g.used i (mem_filter.mp m).2⟩
  have c : R.awake S s ⊆ R.awake S t :=
    fun _ m => mem_filter.mpr ⟨(mem_filter.mp m).1,g.live _ (mem_filter.mp m).2⟩
  have l := card_le_card a
  have u := card_le_card c
  have v : (R.tags S t).card ≤ (R.tags S s).card := by rw [← p]; exact card_image_le
  have w : (R.tags S s).card ≤ S.card := card_image_le
  unfold rankAt
  refine ⟨by omega,fun h => ?_⟩
  have e := eq_of_subset_of_card_le a (by omega)
  have d := eq_of_subset_of_card_le c (by omega)
  have r : Set.InjOn f ↑(R.tags S s) :=
    card_image_iff.mp (by rw [p]; omega)
  refine ⟨fun i m y => (mem_filter.mp (show i ∈ s.done S from
    e.symm ▸ (show i ∈ t.done S from mem_filter.mpr ⟨m,y⟩))).2,
    fun i m y => (mem_filter.mp (show i ∈ R.awake S s from
    d.symm ▸ (show i ∈ R.awake S t from mem_filter.mpr ⟨m,y⟩))).2,?_⟩
  intro i hi j hj z
  apply b.pin_eq
  apply r (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
  rw [q,q]; exact congrArg Cell.pin z

omit [Fintype U] in
theorem Grows.near (g : Grows s t) (h : R.near S s i) : R.near S t i := by
  obtain ⟨j,a,p⟩ := h
  exact ⟨j,a,g.coarse _ _ p⟩

end

/-! One inspection. Use deterministic choices when the costed
algorithm is instantiated. The correctness argument works for every
choice satisfying these two local specifications. -/
section
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} (R : Hubs D H) (S : Finset I) (s : State F H I)
  (n : ℕ) (i : I)

def side (S : Finset I) (i : I) := decide (i ∈ S)
def inserted := s.list.add i (R.ray s.rooms i)
def validKeep (k : H) := R.Keeps s.rooms (R.inserted s i) i k
def validFirst (p : H → I) := R.Picks (contact D (R.inserted s i) i) p
def united (k : H) := R.weld s.rooms (R.inserted s i) i k
def action (k : H) (p : H → I) := R.advance s.rooms s.list n i k p

inductive Visit : State F H I → Prop
  | skip (a : ¬R.pending s i) : Visit s
  | take (a : R.pending s i) (k p) (u : R.validKeep s i k) (v : R.validFirst s i p) :
      Visit (R.action s n i k p)

variable {R S s n i} {t : State F H I} {j : I} {k l : H} {p : H → I}

theorem Visit.settles (a : R.Visit s n i t) : ¬R.pending t i := by
  cases a with
  | skip h => exact h
  | take h _ _ _ _ => exact fun y => y.2 (Or.inl rfl)

theorem Visit.used (a : R.Visit s n i t) : ∀ j, s.list.used j → t.list.used j := by
  cases a with
  | skip => exact fun _ => id
  | take => exact fun _ h => Or.inr h

variable [Fintype U] {E : R.Resolution}

structure Stable (E : R.Resolution) (S : Finset I) (s : State F H I) (n : ℕ) :
    Prop extends Clear E s.rooms s.list n where
  color : Colored (side S) s.rooms s.list
  form : Graded D.B (side S) Bool.not

theorem initial_stable (E : R.Resolution) (g : Graded D.B (side S) Bool.not)
    {q} (h : MonoRow (side S) q D.c) (a : R.Picks D.c p) :
    Stable E S (R.startAt p) 2 := by
  have b : Colored (side S) R.blank (Posted.nil (F := F) (I := I)) :=
    ⟨fun _ _ e => False.elim (e rfl),fun _ m => False.elim m⟩
  exact ⟨Clear.start _ a,b.burn h a _,g⟩

namespace Stable
variable (b : Stable E S s n)
include b

theorem inserted_color (i : I) : Colored (side S) s.rooms (R.inserted s i) :=
  b.color.extend R i

theorem active (h : R.pending s i) : Ledger E s.rooms (R.inserted s i) :=
  b.toLedger.next h.1 h.2

theorem new_signal (i : I) :
    MonoRow (side S) (!(side S i)) (contact D (R.inserted s i) i) :=
  ((b.inserted_color i).posted i (Or.inl rfl)).through b.form (by intro x; simp)

theorem after (a : R.Visit s n i t) : Stable E S t (n+1) := by
  cases a with
  | skip h =>
    exact ⟨⟨b.toLedger,fun k => Nat.lt_succ_of_lt (b.past _),b.linked,b.free⟩,b.color,b.form⟩
  | take h k p u v =>
    exact ⟨b.toClear.success h.1 h.2 u v,
      ((b.inserted_color i).weld_at R i k).burn (b.new_signal _) v n,b.form⟩

theorem united_live (h : R.pending s i) (u : R.validKeep s i k) (l : H) :
    (R.united s i k l).live ↔ (s.rooms l).live := by
  rw [united,weld]; split
  next c => exact ((b.active h).possible (Or.inl rfl) u c).live l
  · rfl

theorem grows (a : R.Visit s n i t) : Grows s t := by
  have d := a.used
  cases a with
  | skip h => exact ⟨d,fun _ => id,fun _ _ => id⟩
  | take h k p u v =>
    let N := R.united s i k
    let r := contact D (R.inserted s i) i
    have l (j) : (s.rooms j).live → (N j).live := (b.united_live h u j).mpr
    refine ⟨d,?_,?_⟩
    · intro j y
      change (R.fire N r p n j).live
      rw [Board.stays (l j y)]; exact l j y
    · intro j w e
      change R.fire N r p n j = R.fire N r p n w
      have m : N j = N w := weld_congr e k
      by_cases q : (s.rooms j).live
      · rw [Board.stays (l _ q),Board.stays (show (N w).live by rw [← m]; exact l _ q),m]
      have a := b.board.alone j (fun y => q (b.board.touched _ y))
      have d := b.board.alone w (fun y => q (by rw [e]; exact b.board.touched _ y))
      rw [← a,← d,leader,leader,e]

end Stable

end

end NR53.Skew.Hubs
