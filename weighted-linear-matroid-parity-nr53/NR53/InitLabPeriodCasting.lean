import NR53.InitLabPeriodCompressed
import NR53.BranchOpen
import NR53.WideLabUpperWaveReady
import NR53.CollectRoot

/-! Each tagged node of the mixed display gives an actual shelf after clipping one virtual marker on every hidden axis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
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
variable {g : Fin n → Pile F} {U₀ : Fin n → Tagged F (Fin n) (Fin (m+n))}

def Sketch (c : Stock F) (t₁ : Palette n m) (s p : Fin n → ℤ) (g : Fin n → Pile F)
    (j : Fin n) (L : Set (Fin n)) (A : Tagged F (Fin n) (Fin (m+n))) :=
  ∃ u, Depicted c t₁ s p u j L A ∧ CorrectDepth u L ∧ EncodedBy c u j L g

theorem Sketch.empty (r : Sketch c t₁ s p g j L A) : A ∅ 0 0 1 1 := by
  obtain ⟨_,v,_⟩ := r
  exact v.empty

theorem Depicted.shelf_of_clip (r : Depicted c t₁ s p u j L A)
    (a : RealPins c t₁) (d : CorrectDepth u L) (y : EncodedBy c u j L g) :
    Shelf s p g j L (Recover.forget A) := by
  induction r generalizing g with
  | @pair p u j L id h other z role =>
    refine .flat h other ?_ (forget_ordinary _)
    intro i m
    have q : 0 = (u i).2.1 := ((d i m).head.mp (z i m)).symm
    have f : bottomFlag c u j i ≠ true := by
      rw [bottomFlag,savedName,ite_eq_left q]
      exact a _ _ role
    rw [← (y i m).len,clippedAt,clipped,ite_eq_right f,z i m]
  | cut w =>
    refine .flat w.held w.other ?_ (Recover.Virtual.forget_tagged _)
    intro i m
    rw [← (y i m).len,(virtual_flag w m).2]
    rfl
  | @node p u j L B t A Q h k w l b pts info lower same place valid _ _ ih =>
    obtain ⟨q,r⟩ := compress_points info pts
      (fun i m => (lower i m).positive a (d.lower pts info m)) y
    refine .high (d:=compressedPlate c B) h k w (fun i m => (r i m).trans (l i m)) b q
      (compressed_inside info) ?_ place valid
    intro i m
    have f := ih i m (d.lower pts info m) (compressed_children (c:=c) info m)
    rw [same i m] at f
    exact f

theorem Sketch.shelf (r : Sketch c t₁ s p g j L A) (a : RealPins c t₁) :
    Shelf s p g j L (Recover.forget A) := by
  obtain ⟨_,v,d,y⟩ := r
  exact v.shelf_of_clip a d y

/-! At a virtual leaf the stored operator is the identity. Dropping its marker leaves the physical matrix and lifted columns unchanged. -/
section
variable {f f' : Fin n → Fin n → F}

theorem LongCard.visible_tree (q : LongCard c t₁ s p u j L)
    (o : ∀ i, s i % 2 = 1) (w : Phys.Tree C root u j L f)
    (e : EncodedBy c u j L g) : Phys.Tree C root g j L f := by
  obtain ⟨t,h,v⟩ := q.full
  have a := virtual_points F L p s j t
  have b := a.change (h':=u) (fun i m =>
    .inr ⟨(v i m).len.symm,(v i m).height.symm,
      fun _ z => ((v i m).cells _ (z.trans_eq (v i m).height.symm)).symm⟩)
  obtain ⟨f',d⟩ := w.opened b (virtual_inside q.held o)
  have x := d.trees j ⟨q.held,ite_eq_left q.held⟩
  rw [virtual_cell q.held] at x
  cases x with
  | leaf a b _ d₀ v =>
    refine .leaf q.held b ?_ d₀ ?_
    · intro i m
      rw [← (e i m).height,(virtual_flag q m).2];rfl
    intro i m
    rw [d.entry i m,v i m,Plate.axis_at]
    simp [virtualPlate]
  | node h _ _ a =>
    have y : 0 < (blankPile F).2.1 := a.exists_at _ h
    exact (Nat.not_lt_zero 0 y).elim

theorem Depicted.tree_of_clip (r : Depicted c t₁ s p u j L A)
    (a : RealPins c t₁) (o : ∀ i, s i % 2 = 1)
    (d : CorrectDepth u L) (y : EncodedBy c u j L g) (w : Phys.Tree C root u j L f) :
    Phys.Tree C root g j L f := by
  induction r generalizing g f with
  | @pair p u j L id h other z role =>
    apply w.change _ (fun _ _ => rfl)
    intro i m
    have q : 0 = (u i).2.1 := ((d i m).head.mp (z i m)).symm
    have f : bottomFlag c u j i ≠ true := by
      rw [bottomFlag,savedName,ite_eq_left q]
      exact a _ _ role
    have v := y i m
    rw [clippedAt,clipped,ite_eq_right f] at v
    exact Or.inr v
  | cut v => exact v.visible_tree o w y
  | @node p u j L B t A Q h k w₀ l b pts info lower same place valid _ _ ih =>
    obtain ⟨f',children⟩ := w.opened pts info
    obtain ⟨q,_⟩ := compress_points info pts
      (fun i m => (lower i m).positive a (d.lower pts info m)) y
    refine .node (d:=compressedPlate c B) h info.child info.subset q ?_ children.cross children.entry
    exact fun i m => ih i m (d.lower pts info m) (compressed_children (c:=c) info m)
      (children.trees i m)

/-! A clipped shelf exposes either a single tagged card or one recorded parent with a tagged child forest. -/
inductive Picture (c : Stock F) (t₁ : Palette n m) (s : Fin n → ℤ) :
    (Fin n → ℤ) → (Fin n → Pile F) → Fin n → Set (Fin n) →
    Tagged F (Fin n) (Fin (m+n)) → Prop
  | pair {p : Fin n → ℤ} {g : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {id : Fin m}
      (held : j ∈ L) (other : ∃ i ∈ L, i ≠ j)
      (zero : ∀ i ∈ L, (g i).2.1 = 0) (role : t₁.role j = some id) :
      Picture c t₁ s p g j L (ordinary F p s j L (id.castAdd n))
  | cut {p : Fin n → ℤ} {g u : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      (zero : ∀ i ∈ L, (g i).2.1 = 0) (w : LongCard c t₁ s p u j L) :
      Picture c t₁ s p g j L (Recover.Virtual.tagged F m p s j L)
  | node {p : Fin n → ℤ} {g : Fin n → Pile F} {j : Fin n}
      {L : Set (Fin n)} {B : Plate F n} {t : ℕ}
      {A : Tagged F (Fin n) (Fin (m+n))}
      {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
      (held : j ∈ L) (pos : 0 < t) (len : ∀ i ∈ L, (g i).1 = t)
      (price : ∀ i ∈ L, p i = stretch B.price j t i)
      (points : B.Points g L) (inside : B.Inside s j L (Recover.forget A))
      (lower : ∀ k ∈ centers B.pin L, Sketch c t₁ s B.price B.old k (B.cell k) (Q k))
      (same : ∀ k ∈ centers B.pin L, Recover.forget (Q k) = B.parts k)
      (valid : Realizes (stretch B.price j t) s (Recover.forget A) (stars F j L))
      (back : Takes (Use Q (centers B.pin L)) A (Spin.single j (vector j B L) (wall B L))) :
      Picture c t₁ s p g j L A

theorem Sketch.picture (r : Sketch c t₁ s p g j L A) (a : RealPins c t₁) :
    Picture c t₁ s p g j L A := by
  obtain ⟨u,v,d,y⟩ := r
  cases v with
  | pair h other z role =>
    refine .pair h other ?_ role
    intro i m
    rw [← (y i m).height,clippedAt,clip_height,(d i m).head.mp (z i m),Nat.zero_sub]
  | cut w =>
    refine .cut ?_ w
    intro i m
    rw [← (y i m).height,(virtual_flag w m).2];rfl
  | @node p u j L B t A Q h k w l b pts info lower same _ valid _ back =>
    obtain ⟨q,r⟩ := compress_points info pts
      (fun i m => (lower i m).positive a (d.lower pts info m)) y
    refine .node (B:=compressedPlate c B) (Q:=Q) h w (fun i m => (r i m).trans (l i m))
      b q (compressed_inside info) ?_ same (valid _ w) ?_
    · exact fun i m => ⟨_,lower i m,d.lower pts info m,compressed_children info m⟩
    intro J w b x y u
    obtain ⟨r,⟨k,v,z⟩,e⟩ := back u
    have f : Subtrees B s L B.old (fun i => Recover.forget (Q i)) :=
      fun i m => (lower i m).shelf
    exact ⟨r,⟨k,v,z⟩,(Phys.Reader.expose (j:=j) (d:=B) (f.located info z.join)).trans e⟩

end

end

/-! Mixed leaves carry the owner, support, price parity and surviving row for anyone inspecting the postorder. -/
section
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

structure Casting (n m : ℕ) where
  root : Fin n → Fin n
  atom : Fin (m+n) → Set (Fin n)
  shape : Fin n → Spin.Structure (Fin n)
  duration : Fin n → ℕ

variable {w : Casting n m}

structure Casts (w : Casting n m) (c : Stock F) (t₁ : Palette n m)
    (π s : Fin n → ℤ) : Prop where
  real : RealPins c t₁
  realAtom : ∀ j k, t₁.role j = some k → w.atom (k.castAdd n) = part w.root j
  pair : ∀ j k, t₁.role j = some k → ∀ i, w.root i = j → i ≠ j →
    Refill.localName w.root j i ∧ s j = s i ∧ (π i + π j) % 2 = 0
  marks : ∀ i, c.virtual i.val = c.virtual (w.root i).val
  cutAtom : ∀ i, c.virtual i.val = true → w.atom (Recover.Virtual.tag m i) = {i,w.root i}
  cutShape : ∀ i, c.virtual i.val = true →
    (w.shape i).zone = part w.root (w.root i) ∧ 0 < w.duration i
  cutSide : ∀ j, c.virtual j.val = true → w.root j = j →
    (∃ i ∈ part w.root j, s i ≠ -1) ∧
    (∀ i ∈ part w.root j, ∀ k ∈ part w.root j, π i % 2 = π k % 2) ∧
    (∀ k ∈ part w.root j, ∃ i ∈ part w.root j, Spin.Deferred.edge j k s i ≠ -1)

def MapsCuts (w : Casting n m) : Upper (Fin n) → Prop
  | .real _ => True
  | .cut l α => ∃ j ∈ α.zone, w.root j = j ∧ w.shape j = α ∧ (w.duration j : ℤ) = l
  | .merge a b => MapsCuts w a ∧ MapsCuts w b
  | .rise _ a => MapsCuts w a

structure Markers (w : Casting n m) (c : Stock F) (π s : Fin n → ℤ)
    (X : Upper (Fin n)) : Prop where
  uniform : X.uniform s
  labels : Refill.Labels w.root w.root X
  fees : X.FitsLeaves π s
  lasts : X.Lasting w.root s
  maps : MapsCuts w X
  cuts : ∀ i, i ∈ X.hidden ↔ i ∈ X.zone ∧ c.virtual i.val = true

theorem Markers.clear : Markers w c π s (.real .void) :=
  ⟨True.intro,True.intro,True.intro,True.intro,True.intro,
    fun _ => iff_of_false id (fun k => k.1)⟩

theorem Markers.link (r : Markers w c π s X) (e : Markers w c π s Y) :
    Markers w c π s (.merge X Y) :=
  ⟨⟨r.uniform,e.uniform⟩,⟨r.labels,e.labels⟩,⟨r.fees,e.fees⟩,⟨r.lasts,e.lasts⟩,
   ⟨r.maps,e.maps⟩,fun i => (or_congr (r.cuts i) (e.cuts i)).trans or_and_right.symm⟩

theorem Markers.lift (r : Markers w c π s X) {l : ℤ} :
    Markers w c π s (.rise l X) :=
  ⟨r.uniform,r.labels,r.fees,r.lasts,r.maps,r.cuts⟩

end

end NR53.Branched.Rescan.Period
