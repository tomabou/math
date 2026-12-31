import NR53.Fan
import NR53.NameMatch

/-! P.6 and P.9. Ordinary pair indices for real rows, selectors,
grouped columns and the pure column pairs. Unused unit columns
stay outside this enumeration. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Fan
open Finset Matrix Ordinary
variable {I A H P F : Type} [Field F] {r p : ℕ}
  {d : Fan I A H} {J K : Selection p} {S T : Selection r}

section

abbrev Rows (d : Fan I A H) := {a // d.row a = true}
abbrev Ports (d : Fan I A H) (P : Type) := d.Rows ⊕ H ⊕ A ⊕ P

structure Arraying (d : Fan I A H) (P : Type) (S : Selection r) (p : ℕ) where
  pair : d.Ports P ≃ Fin p
  free : (P × Bool) ⊕ ↥S → I
  inj : Function.Injective free
  separate : ∀ a i, d.pos a ≠ free i

namespace Arraying
variable (a : d.Arraying P S p)

def wherePair : Ports d P → Bool → Slot I A H
  | .inl y, b => .inr (.inl y.val,b)
  | .inr (.inl h), b => .inr (.inr (.inl h),b)
  | .inr (.inr (.inl z)), b => .inr (.inr (.inr z),b)
  | .inr (.inr (.inr i)), b => .inl (a.free (.inl (i,b)))

def place : End p S → Slot I A H
  | (.inl j,b) => a.wherePair (a.pair.symm j) b
  | (.inr i,_) => .inl (a.free (.inr i))

theorem on_pair (i : Ports d P) (b : Bool) :
    a.place (realName (a.pair i) b) = a.wherePair i b := by
  simp [realName,place]

theorem distinct {i j : End p S} (x : ¬dummy i) (y : ¬dummy j)
    (e : a.place i = a.place j) : i = j := by
  have l := a.inj
  rcases i with ⟨i|i,b⟩ <;> rcases j with ⟨j|j,c⟩
  · obtain ⟨(u|h|z|f),rfl⟩ := a.pair.surjective i
    all_goals obtain ⟨(v|k|s|g),rfl⟩ := a.pair.surjective j
    all_goals simp [place,wherePair,l.eq_iff] at e ⊢
    all_goals first | exact e | exact ⟨Subtype.ext e.1,e.2⟩
  · obtain ⟨(u|h|z|f),rfl⟩ := a.pair.surjective i
    all_goals simp [place,wherePair,l.eq_iff] at e
  · obtain ⟨(u|h|z|f),rfl⟩ := a.pair.surjective j
    all_goals simp [place,wherePair,l.eq_iff] at e
  · simp only [place,Sum.inl.injEq,l.eq_iff,Sum.inr.injEq] at e
    simp [dummy] at x y
    simp [x,y,e]

theorem actual (u : Removed J K S T ⊕ Inserted J K) :
    ¬ dummy (names J K S T u) := by
  rcases u with ((⟨i,b⟩|i)|⟨i,b⟩) <;> simp [names,lost,rowEnd,realName,unitName,dummy]

theorem unique (J K : Selection p) (T : Selection r) :
    Function.Injective (a.place ∘ names J K S T) :=
  fun _ _ e => names_inj _ _ _ _ (a.distinct (actual _) (actual _) e)

def toggle (J K : Selection p) (i : Fin p) := i ∈ J \ K ∨ i ∈ K \ J

theorem on_support (i : End p S) :
    i ∈ Set.range (names J K S T) ↔ ¬ dummy i ∧
      Sum.elim (toggle J K) (fun j : ↥S => j.val ∈ S \ T) i.1 := by
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨actual _,?_⟩
    rcases u with ((⟨i,b⟩|i)|⟨i,b⟩)
    · exact Or.inl i.property
    · exact i.property
    · exact Or.inr i.property
  · rcases i with ⟨i|i,b⟩
    · rintro ⟨_,h|h⟩
      · exact ⟨.inl (.inl (⟨i,h⟩,b)),rfl⟩
      · exact ⟨.inr (⟨i,h⟩,b),rfl⟩
    · rintro ⟨q,h⟩
      cases b
      · exact ⟨.inl (.inr ⟨i.val,h⟩),rfl⟩
      · exact (q ⟨rfl,i,rfl⟩).elim

end Arraying

end

/-! Determine exactly which terminals occur in an exchange. -/
namespace Arraying
variable (a : d.Arraying P S p)

def freePart (L : Set (Ports d P)) (T : Selection r) : Set I :=
  a.free '' {i | Sum.elim
    (fun u => Sum.inr (Sum.inr (Sum.inr u.1)) ∈ L) (fun v => v.val ∈ S \ T) i}

def rowsPart (L : Set (Ports d P)) : Set A :=
  {i | ∃ h : d.row i = true, Sum.inl ⟨i,h⟩ ∈ L}

def gatePart (L : Set (Ports d P)) : Set H :=
  {h | Sum.inr (Sum.inl h) ∈ L}

def optionPart (L : Set (Ports d P)) : Set A :=
  {i | Sum.inr (Sum.inr (Sum.inl i)) ∈ L}

def change (J K : Selection p) : Set (Ports d P) :=
  {i | toggle J K (a.pair i)}

theorem avoids (L : Set (Ports d P)) (T : Selection r) :
    ∀ i, d.pos i ∉ a.freePart L T := by
  rintro i ⟨j,_,v⟩
  exact a.separate _ _ v.symm

theorem side_row (L : Set (Ports d P)) : ∀ i ∈ rowsPart L, d.row i = true := by
  rintro i ⟨h,_⟩
  exact h

theorem image (J K : Selection p) (T : Selection r) :
    let L := a.change J K
    Set.range (a.place ∘ names J K S T) =
      take (a.freePart L T) (rowsPart L) (gatePart L) (optionPart L) := by
  let L := a.change J K
  have c (i : Ports d P) (b : Bool) (h : i ∈ L) :
      a.wherePair i b ∈ Set.range (a.place ∘ names J K S T) := by
    rw [Set.range_comp,← a.on_pair]
    exact ⟨realName (a.pair i) b,(on_support _).mpr ⟨by simp [dummy,realName],h⟩,rfl⟩
  ext u
  rw [Set.range_comp]
  constructor
  · rintro ⟨⟨i|i,b⟩,m,rfl⟩
    · obtain ⟨j,rfl⟩ := a.pair.surjective i
      have h : j ∈ L := ((on_support _).mp m).2
      rw [show a.place (.inl (a.pair j),b) = _ from a.on_pair j b]
      rcases j with y|k|z|i
      · exact ⟨y.property,h⟩
      · exact h
      · exact h
      · exact ⟨.inl (i,b),h,rfl⟩
    · exact ⟨.inr i,((on_support _).mp m).2,rfl⟩
  · rw [← Set.range_comp]
    rcases u with i|⟨y|k|z,b⟩
    · rintro ⟨(⟨j,b⟩|i),m,rfl⟩
      · exact c (.inr (.inr (.inr j))) b m
      · rw [Set.range_comp]
        exact ⟨unitName p i,(on_support _).mpr ⟨by simp [unitName,dummy],m⟩,rfl⟩
    · rintro ⟨h,t⟩
      exact c (.inl ⟨y,h⟩) b t
    · exact c (.inr (.inl k)) b
    · exact c (.inr (.inr (.inl z))) b

theorem assign (J : Selection p) (L : Set (Ports d P)) :
    ∃ K, a.change J K = L := by
  classical
  let K := univ.filter (fun i => (i ∈ J ∧ a.pair.symm i ∉ L) ∨ (i ∉ J ∧ a.pair.symm i ∈ L))
  refine ⟨K,?_⟩
  ext j
  simp [change,toggle,K]
  tauto

end Arraying

/-! The P.9 reduction expressed in terms of the local entries of
the ordinary chart. This also covers representatives that use no
ordinary column pairs or no auxiliary rows. -/
section
variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
  [Fintype H] [DecidableEq H] {B : Matrix I I F} {M : Mat F r p}
  {a : d.Arraying P S p} {e : LocalAxes J S ≃ Fin r}
namespace Arraying

section

def wire (a : d.Arraying P S p) (B : Matrix I I F) (x y : End p S) :=
  relay (Key A H) B (d.tag (a.place x)) (d.tag (a.place y))

omit [Fintype A] [Fintype H] [DecidableEq I] in
theorem wire_flip (alt : Alt B) (x y : End p S) :
    a.wire B x y = -a.wire B y x := by
  unfold wire
  generalize d.tag (a.place x) = i
  generalize d.tag (a.place y) = j
  rcases i with i|⟨i,b⟩ <;> rcases j with j|⟨j,c⟩
  · exact alt.entry _ _
  · simp [relay]
  · simp [relay]
  cases b <;> cases c <;> by_cases q : i = j <;> simp [relay,q,Ne.symm]

structure Wired (a : d.Arraying P S p) (B : Matrix I I F) (M : Mat F r p)
    (e : LocalAxes J S ≃ Fin r) : Prop where
  alt : Alt B
  initial : Completed M J S
  rows : ∀ i k : LocalAxes J S, a.wire B (rowEnd p i) (rowEnd p k) = 0
  cols : ∀ i j, i ∉ J → j ∉ J → ∀ b c, a.wire B (realName i b) (realName j c) = 0
  rect : ∀ l : LocalAxes J S, ∀ i, i ∉ J → ∀ b,
    a.wire B (rowEnd p l) (realName i b) = chart M e (e l) (i,b)

def realSet (a : d.Arraying P S p) (L : Set (Ports d P)) (T : Selection r) :=
  a.freePart L T ∪ d.pos '' optionPart L

namespace Wired
variable (h : a.Wired B M e)
include h

omit [Fintype A] [Fintype H] [DecidableEq I] in
theorem matrix (K : Selection p) (T : Selection r) :
    let f := d.tag ∘ (a.place ∘ names J K S T)
    (relay (Key A H) B).submatrix f f = biForm (minor M e K T) := by
  ext (i|i) (j|j)
  · exact h.rows _ _
  · exact h.rect _ _ (mem_sdiff.mp j.1.property).2 _
  · exact (wire_flip h.alt _ _).trans (congrArg Neg.neg
      (h.rect _ _ (mem_sdiff.mp i.1.property).2 _))
  · exact h.cols _ _ (mem_sdiff.mp i.1.property).2 (mem_sdiff.mp j.1.property).2 _ _

theorem exact (u : T ⊆ S) (K : Selection p) :
    let L := a.change J K
    Completed M K T ↔ d.Aligned (rowsPart L) (gatePart L) (optionPart L) ∧
      NonsingularOn B (a.realSet L T) := by
  rw [← regular_iff_completed h.initial e K u,← h.matrix K T]
  exact Fan.regular B (a.avoids _ _) (side_row _) (a.unique _ _ _) (a.image _ _ _)

theorem realizes (u : T ⊆ S) (L : Set (Ports d P))
    (l : d.Aligned (rowsPart L) (gatePart L) (optionPart L))
    (z : NonsingularOn B (a.realSet L T)) :
    ∃ K, Completed M K T ∧ a.change J K = L := by
  obtain ⟨K,rfl⟩ := a.assign J L
  exact ⟨K,(h.exact u K).mpr ⟨l,z⟩,rfl⟩

end Wired

end

/-! Formula P9.1 and decoding, including the restriction that the
new units can only be chosen among the units present at entry. -/
section

def root (a : d.Arraying P S p) (L : Set P) (C : Set A) (T : Selection r) :=
  a.free '' {i | Sum.elim (fun j => j.1 ∈ L) (fun u => u.val ∈ S \ T) i} ∪ d.pos '' C

def allowed (d : Fan I A H) (C : Set A) :=
  Set.InjOn d.side C ∧ ∀ h, (h,false) ∈ d.side '' C ↔ (h,true) ∈ d.side '' C

def direct (L : Set (Ports d P)) : Set P := {j | .inr (.inr (.inr j)) ∈ L}

def reaches (a : d.Arraying P S p) (B : Matrix I I F) (T : Selection r) :=
  T ⊆ S ∧ ∃ L C, allowed d C ∧ NonsingularOn B (a.root L C T)

def extend (d : Fan I A H) (L : Set P) (Y : Set A) (Z : Set H) (C : Set A) : Set (Ports d P) :=
  {i | match i with
  | .inl y => y.val ∈ Y
  | .inr (.inl h) => h ∈ Z
  | .inr (.inr (.inl z)) => z ∈ C
  | .inr (.inr (.inr j)) => j ∈ L}

namespace Wired
variable (h : a.Wired B M e)
include h

theorem choices (k : Completed M K T) (q : T ⊆ S) :
    let L := a.change J K
    allowed d (optionPart L) ∧ NonsingularOn B (a.root (direct L) (optionPart L) T) := by
  obtain ⟨c,b⟩ := (h.exact q K).mp k
  exact ⟨aligned_exists.mp ⟨_,_,c⟩,b⟩

theorem reachable (T : Selection r) :
    a.reaches B T ↔ T ⊆ S ∧ ∃ K, Completed M K T := by
  refine and_congr_right fun q => ?_
  constructor
  · rintro ⟨L,C,m,t⟩
    obtain ⟨Y,Z,z⟩ := (aligned_exists (d := d) (C := C)).mpr m
    have y : rowsPart (extend d L Y Z C) = Y := by
      ext j
      exact ⟨fun ⟨_,h⟩ => h,fun u => ⟨((z.switches j).mp u).1,u⟩⟩
    have s : d.Aligned (rowsPart (extend d L Y Z C)) (gatePart (extend d L Y Z C))
        (optionPart (extend d L Y Z C)) := by rw [y]; exact z
    obtain ⟨K,k,_⟩ := h.realizes q (extend d L Y Z C) s t
    exact ⟨K,k⟩
  · rintro ⟨K,k⟩
    exact ⟨_,_,h.choices k q⟩

theorem maximum (k : Completed M K T) (q : T ⊆ S)
    (best : ∀ U, Free M U → U.card ≤ K.card) :
    a.reaches B T ∧ (S \ T).card = 2*(K.card - J.card) ∧
      ∀ V, a.reaches B V → (S \ V).card ≤ (S \ T).card := by
  have x := h.initial.2
  have y := k.2
  have t := card_sdiff_add_card_eq_card q
  refine ⟨(h.reachable _).mpr ⟨q,K,k⟩,by omega,?_⟩
  intro V z
  obtain ⟨u,E,w⟩ := (h.reachable _).mp z
  have := card_sdiff_add_card_eq_card u
  have := best _ w.free
  have := w.2
  omega

end Wired

end

end Arraying
end

end NR53.Skew.Fan
