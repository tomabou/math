import NR53.InitLabPeriodCombine
import NR53.InitLabPeriodClipping

/-! Reading an ordinary tag or a virtual tag chooses exactly two distinct axes, in the exterior order prescribed by the leaf. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Finset Matrix Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t : ℕ} {L M : Set (Fin n)} {j i : Fin n}
  {S T : Set G} {s p : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) E} {Q : G → Tagged F (Fin n) E}
  {w b u d : ℤ} {atom : E → Set (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y z t₀ : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

section

theorem Traces.pair (h : i ∈ L) (k : j ∈ L) (e : i ≠ j) :
    Traces L {i,j} (LinearEquiv.refl _ _) (basisElt F i * basisElt F j) := by
  refine ⟨Set.insert_subset h (Set.singleton_subset_iff.mpr k), [j,i],by simp [Ne.symm e],
    fun v => by simp [or_comm],fun z => Pick.full.central z,?_⟩
  change _ = basisElt F i * (basisElt F j * 1)
  rw [mul_one]

namespace Explains

theorem pair {r : E} (h : j ∈ L) (a : ∀ i ∈ L, i ≠ j → atom r = {i,j}) :
    Explains atom L (LinearEquiv.refl _ _) (ordinary F p s j L r) := by
  rintro _ _ _ _ _ (⟨rfl,_,_,rfl,_⟩|⟨rfl,i,t,g,_,_,rfl,_⟩)
  · rw [chosen_nil]
    exact Traces.unit (confined_id _ _)
  rw [chosen_single,a i t g]
  exact Traces.pair t h g

theorem virtual {f : Fin (m+n) → Set (Fin n)} (h : j ∈ L)
    (a : ∀ i ∈ L, i ≠ j → f (Recover.Virtual.tag m i) = {i,j}) :
    Explains f L (LinearEquiv.refl _ _) (Recover.Virtual.tagged F m p s j L) := by
  rintro _ _ _ _ _ (⟨rfl,_,_,rfl,_⟩|⟨i,t,g,rfl,_,_,rfl,_⟩)
  · rw [chosen_nil]
    exact Traces.unit (confined_id _ _)
  rw [chosen_single,a i t g]
  exact Traces.pair t h g

end Explains

end

/-! The same untagged operator transports the exact tag explanation through an archived or freshly emitted card. -/
namespace Explains
variable {tagged₀ : Tagged F (Fin n) (Fin m)} {f : Fin (m+n) → Set (Fin n)}

theorem ascend {M : Form F (Fin n → F)} {v : Fin n → F} (r : v j = 1)
    (k : Explains atom L A₀ A) (e : Takes A A' (single j v M)) :
    Explains atom L (A₀.trans (liftAt M j v r)) A' := by
  intro J w b x y u
  obtain ⟨z,⟨_,_,g⟩,rfl⟩ := e u
  exact (k g).extend _

open Phys.Reader

end Explains

end

/-! A mixed physical shelf retains the primitive pair IDs at real leaves and a single exposed tag family at each virtual leaf. -/
section
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level Tables
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
open Wedge.Spin
variable {k₀ : Fin m} {A₀ : Tagged F (Fin n) (Fin m)}
  {Q' : Fin n → Tagged F (Fin n) (Fin m)} {L₀ : Set (Fin n)}

inductive Depicted (c : Stock F) (t₁ : Palette n m) (s : Fin n → ℤ) :
    (Fin n → ℤ) → (Fin n → Pile F) → Fin n → Set (Fin n) →
    Tagged F (Fin n) (Fin (m+n)) → Prop
  | pair {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {id : Fin m}
      (held : j ∈ L) (other : ∃ i ∈ L, i ≠ j)
      (zero : ∀ i ∈ L, (u i).1 = 0) (role : t₁.role j = some id) :
      Depicted c t₁ s p u j L (ordinary F p s j L (id.castAdd n))
  | cut {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} (c₀ : LongCard c t₁ s p u j L) :
      Depicted c t₁ s p u j L (Recover.Virtual.tagged F m p s j L)
  | node {p : Fin n → ℤ} {u : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {B : Plate F n} {t : ℕ}
      {A : Tagged F (Fin n) (Fin (m+n))}
      {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
      (held : j ∈ L) (other : ∃ i ∈ L, i ≠ j)
      (pos : 0 < t) (len : ∀ i ∈ L, (u i).1 = t)
      (price : ∀ i ∈ L, p i = stretch B.price j t i)
      (points : B.Points u L) (inside : B.Inside s j L (Recover.forget A))
      (lower : ∀ k ∈ centers B.pin L, Depicted c t₁ s B.price B.old k (B.cell k) (Q k))
      (same : ∀ k ∈ centers B.pin L, Recover.forget (Q k) = B.parts k)
      (place : Located (Recover.forget A) L)
      (valid : ∀ t : ℕ, 0 < t → Realizes (stretch B.price j t) s (Recover.forget A) (stars F j L))
      (blank : A ∅ 0 0 1 1)
      (back : Takes (Use Q (centers B.pin L)) A (B.expose j)) :
      Depicted c t₁ s p u j L A

theorem Depicted.shelf (r : Depicted c t₁ s p u j L A) :
    Shelf s p u j L (Recover.forget A) := by
  induction r with
  | pair h g y _ => exact .flat h g y (forget_ordinary _)
  | cut v => exact v.certified.shelf
  | node h g a l p pts inS _ eq v w _ _ ih =>
    exact .high h g a l p pts inS (fun i m => by rw [← eq _ m];exact ih _ m) v w

theorem Depicted.empty (r : Depicted c t₁ s p u j L A) : A ∅ 0 0 1 1 := by
  cases r with
  | pair => exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cut => exact Recover.Virtual.empty
  | node => assumption

/-! Extending the key space by virtual tags preserves the complete earlier derivation at a sealed small card. -/
theorem extend_pair (k : Fin m) (j : Fin n) (L : Set (Fin n)) (p s : Fin n → ℤ) :
    extendIds (ordinary F p s j L k) = ordinary F p s j L (k.castAdd n) := by
  funext J w b x y
  apply propext
  constructor
  · rintro ⟨K,rfl,h⟩
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · exact Or.inl ⟨by simp,h⟩
    exact Or.inr ⟨by simp [embedId];rfl,h⟩
  rintro (⟨rfl,h⟩|⟨rfl,h⟩)
  · exact ⟨∅,by simp,Or.inl ⟨rfl,h⟩⟩
  exact ⟨{k},by simp [embedId];rfl,Or.inr ⟨rfl,h⟩⟩

theorem extend_union {S : Set (Fin n)} {J : Finset (Fin m)}
    {x y : Ext F (Fin n → F)} {w b : ℤ} (v : Use Q' S J w b x y) :
    Use (fun j => extendIds (Q' j)) S (J.map (embedId m n)) w b x y := by
  induction v with
  | empty => rw [map_empty];exact .empty _
  | take h q _ ih =>
    rw [map_union]
    exact .take h ⟨_,rfl,q⟩ ih

theorem extend_back (r : Takes (Use Q' (centers B.pin L)) A₀ (B.expose j)) :
    Takes (Use (fun i => extendIds (Q' i)) (centers B.pin L)) (extendIds A₀) (B.expose j) := by
  rintro _ _ _ _ _ ⟨J,rfl,h⟩
  obtain ⟨x,⟨b,u,v⟩,rfl⟩ := r h
  exact ⟨x,⟨b,u,extend_union v⟩,rfl⟩

theorem depict_badge {α : Fin n → Fin m → Prop} {v : Inventory F (Fin m) n}
    (r : Badge α v s p u j L A₀)
    (e : ∀ i k, α i k → t₁.role i = some k) :
    Depicted c t₁ s p u j L (extendIds A₀) := by
  induction r with
  | leaf h g a id y w =>
    rw [w,extend_pair]
    exact .pair h g a (e _ id y)
  | @high p h j L A B t G u v y l w g b _ parts loc valid blank back _ ih =>
    refine .node (B:=B) (Q:=fun i => extendIds (G i)) u v y l w g
      ?_ ih (fun i k => (extend_forget _).trans (parts i k)) ?_ ?_
      ⟨∅,by simp,blank⟩ (extend_back back)
    · rwa [extend_forget]
    · rwa [extend_forget]
    rw [extend_forget]
    exact valid

/-! A live high card admits the revised child families and the same untagged action on their raw supports. -/
theorem OpenCard.depicted (d : OpenCard B a γ s p u j L t P)
    (v : ∀ k ∈ centers B.pin L, Depicted c t₁ s B.price B.old k (B.cell k) (Q k)) :
    Depicted c t₁ s p u j L (a.session B j L Q) := by
  let terms := fun i => Recover.forget (Q i)
  have f : Subtrees B s L B.old terms := fun k g => (v k g).shelf
  have g := d.points
  refine .node (B:=revise B B.old terms) (Q:=Q) d.held d.other d.positive d.len d.price
    ⟨g.exists_at,g.from_old,g.head,g.coeff,g.entry⟩ ?_ v (fun _ _ => rfl) ?_ ?_ ?_ ?_
  · rw [d.split.forget]
    exact assembled_inside d.inside f
  · rw [d.split.forget]
    exact assembled_place d.inside f d.held
  · rw [d.split.forget]
    exact assembled_real (d:=B) d.inside f d.low d.odd d.positive d.real
  · rw [d.split.mounted]
    refine ⟨1,1,.empty _,?_,?_⟩
    · change Wedge.push _ ((wall B L).C 1) = 1
      rw [Form.one,map_one]
    change focus j (Wedge.push _ ((exactForm B.price (wall B L)).C 1)) = 1
    rw [Form.one,map_one,focus_empty]
  rw [d.split.mounted]
  rintro J w b _ _ ⟨x,y,u,rfl,_⟩
  have t₀ := f.located d.inside u.join
  exact ⟨x,⟨b,y,u⟩,(Phys.Reader.expose (j:=j) (d:=B) t₀).symm⟩

/-! Every served target retains its complete leaf and high-card information for deriving the physical postorder trace. -/
theorem TaggedTree.depicted (r : TaggedTree t₁ γ s p u j L A)
    (h : TwoAxes L) (v : i ∈ L)
    (m : ∃ b : Fin n, ∃ id : Fin m, savedName (u i) j.val 0 = b.val ∧ t₁.role b = some id) :
    Depicted c t₁ s p u j L A := by
  induction r with
  | @flat p u j L z q =>
    obtain ⟨b,id,e,y⟩ := m
    rw [savedName,ite_eq_left (z i v).symm,Fin.val_inj] at e
    subst b
    rw [Palette.terminal,y]
    exact .pair q.shelf.held q.shelf.other (fun i w => by
      cases q.shelf with
      | flat _ _ empty _ => exact empty _ w
      | high _ _ _ _ _ a => exact ((a.exists_at i w).ne' (z i w)).elim) y
  | @high p u j L B a t P Q g _ ih =>
    apply g.depicted
    intro k q
    have e := g.binary h q
    have w : i ∈ B.cell k := e.symm ▸ v
    obtain ⟨b,id,v₀,t₀⟩ := m
    exact ih k q (by rwa [e]) w
      ⟨b,id,(bottom_before g.points v w).symm.trans v₀,t₀⟩

theorem Produced.depicted (r : Produced c t₁ γ s H p u j L A) :
    Depicted c t₁ s p u j L A := by
  induction r with
  | ordinary h g q =>
    obtain ⟨b,id,w,t,_⟩ := g
    exact q.depicted h q.certified.shelf.held ⟨b,id,w,t⟩
  | compressed q => exact .cut q
  | archived q =>
    obtain ⟨_,_,u,v⟩ := q.mark
    exact depict_badge v u
  | opened _ _ q _ ih => exact q.depicted ih

/-! An axis is clipped exactly when its bottom pin names a virtual leaf. This property is inherited by the children of a positive card. -/
section
variable {g : Fin n → Pile F} {U₀ : Fin n → Tagged F (Fin n) (Fin (m+n))}

def RealPins (c : Stock F) (t₁ : Palette n m) :=
  ∀ i k, t₁.role i = some k → c.virtual i.val ≠ true

def bottomFlag (c : Stock F) (u : Fin n → Pile F) (j i : Fin n) :=
  c.virtual (savedName (u i) j.val 0)

def clippedAt (c : Stock F) (u : Fin n → Pile F) (j i : Fin n) :=
  clipped i.val (bottomFlag c u j i) (u i)

def compressedOld (c : Stock F) (B : Plate F n) :=
  fun i => clippedAt c B.old (B.pin i) i

def compressedPlate (c : Stock F) (B : Plate F n) :=
  revise B (compressedOld c B) B.parts

def PositivePins (c : Stock F) (u : Fin n → Pile F) (j : Fin n) (L : Set (Fin n)) :=
  ∀ i ∈ L, bottomFlag c u j i = true → 0 < (u i).2.1

def CorrectDepth (u : Fin n → Pile F) (L : Set (Fin n)) :=
  ∀ i ∈ L, TrueDepth (u i)

theorem virtual_flag (r : LongCard c t₁ s p u j L) (v : i ∈ L) :
    bottomFlag c u j i = true ∧ clippedAt c u j i = blankPile F := by
  obtain ⟨t,h,f⟩ := r.full
  have g : (u i).2.1 = 1 := (f i v).height
  have e : savedName (u i) j.val 0 = j.val := by
    rw [savedName,g,ite_eq_right (by decide),(f i v).cells _ (by omega)]
    simp [virtualPile,Pile.add,blankPile]
  have m : bottomFlag c u j i = true := by rw [bottomFlag,e,r.dummy]
  exact ⟨m,by rw [clippedAt,m,clipped,ite_eq_left rfl,g];rfl⟩

theorem bottom_eq (g : B.Points u L) (v : i ∈ L) :
    bottomFlag c u j i = bottomFlag c B.old (B.pin i) i :=
  congrArg c.virtual (bottom_before g v (b:=B.pin i) rfl)

theorem CorrectDepth.lower (q : CorrectDepth u L) (e : B.Points u L)
    (d : B.Inside s j L P) (v : i ∈ centers B.pin L) : CorrectDepth B.old (B.cell i) := by
  intro k h
  have z := d.subset _ v h
  have a := e.from_old _ z
  exact ((q _ z).below.pop (e.exists_at _ z)).same
    ⟨a.len.symm,a.height.symm,fun _ t => (a.cells _ (t.trans_eq a.height.symm)).symm⟩

theorem Depicted.positive (r : Depicted c t₁ s p u j L A)
    (a : RealPins c t₁) (d : CorrectDepth u L) : PositivePins c u j L := by
  intro i v f
  cases r with
  | pair h other z role =>
    have b : 0 = (u i).2.1 := ((d i v).head.mp (z i v)).symm
    rw [bottomFlag,savedName,ite_eq_left b] at f
    exact (a _ _ role f).elim
  | cut w =>
    obtain ⟨t,_,y⟩ := w.full
    exact Nat.zero_lt_one.trans_eq (y _ v).height.symm
  | node _ _ _ _ _ pts => exact pts.exists_at i v

/-! Projecting out a virtual marker leaves the stored header and its active table cells intact at every strict ancestor. -/
def EncodedBy (c : Stock F) (u : Fin n → Pile F) (j : Fin n)
    (L : Set (Fin n)) (g : Fin n → Pile F) :=
  ∀ i ∈ L, Pile.Same (clippedAt c u j i) (g i)

theorem compressed_inside (d : B.Inside s j L P) :
    (compressedPlate c B).Inside s j L P :=
  ⟨d.child,d.subset,d.pinned,d.price,d.distinct,d.legal,d.raw⟩

theorem compressed_children (_d : B.Inside s j L P) (_f : i ∈ centers B.pin L) :
    EncodedBy c B.old i (B.cell i) (compressedPlate c B).old := by
  intro k v
  change Pile.Same _ (clippedAt c B.old (B.pin k) k)
  rw [show B.pin k = i from v]
  exact Pile.Same.refl _

theorem compress_points (d : B.Inside s j L P) (e : B.Points u L)
    (v : ∀ i ∈ centers B.pin L, PositivePins c B.old i (B.cell i))
    (z : EncodedBy c u j L g) :
    (compressedPlate c B).Points g L ∧ ∀ i ∈ L, (g i).1 = (u i).1 := by
  have one (i) (m : i ∈ L) := e.exists_at i m
  have both (i) (m : i ∈ L) :
      Retains (u i) (clippedAt c u j i) ∧
      Pile.Same (clipped i.val (bottomFlag c u j i) (Pile.pop (u i)))
        (Pile.pop (clippedAt c u j i)) := by
    apply clip_above i.val (bottomFlag c u j i) (one _ m)
    intro b
    have f := v (B.pin i) (d.child _ m) i rfl ((bottom_eq e m).symm.trans b)
    rw [(e.from_old i m).height,Pile.pop] at f
    change 0 < (u i).2.1-1 at f
    omega
  have w (i) (m : i ∈ L) :
      (Pile.top (g i)).2 = (Pile.top (u i)).2 := by
    rw [← (z i m).last (both i m).1.positive]
    exact (both i m).1.data
  refine ⟨⟨fun i m => (both i m).1.positive.trans_eq (z i m).height,?_,?_,?_,?_⟩,
    fun i m => (z i m).len.symm.trans (both i m).1.len⟩
  · intro i m
    have r := both i m
    apply Pile.Same.trans _ (r.2.trans ((z i m).prev r.1.positive))
    change Pile.Same (clippedAt _ _ _ _) _
    rw [clippedAt,← bottom_eq (j:=j) e m]
    exact clip_same _ _ (e.from_old i m)
  · intro i m
    rw [w i m]
    exact e.head _ m
  · intro i m
    rw [w i m]
    exact e.coeff _ m
  intro i m k f
  rw [w i m]
  exact e.entry i m k f

end

end

end NR53.Branched.Rescan.Period
