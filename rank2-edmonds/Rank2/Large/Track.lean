import Rank2.Large.Zones

/-! Active groups coarsen monotonically. All lost labels lie within
bounded groups meeting one of the discarded bucket addresses. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Zones
open Finset Matrix

variable {X T C U I K : Type} [Field K]
    [Fintype X] [Fintype C] [DecidableEq X] [DecidableEq U]
    {l : ℕ} {k : Keys X U l} {M : Marking X T C} {S : Finset X}
    {A Y Y' : C × Bool → Matrix U T K} {F F' : C × Bool → Finset U}
    {p : Zones X}

structure Track (p : Zones X) (k : Keys X U l) (M : Marking X T C)
    (S : Finset X) (F : C × Bool → Finset U) (Y : C × Bool → Matrix U T K) : Prop where
  valid : p.Valid (Fintype.card C)
  sub : p.active ⊆ S
  contained : ∀ x ∈ p.active, ∀ y ∈ p.group x, Collinear M Y x y
  paid : S \ p.active ⊆ p.cover (k.suspects F)

structure Ready (p : Zones X) (k : Keys X U l) (M : Marking X T C)
    (S : Finset X) (F : C × Bool → Finset U) (Y : C × Bool → Matrix U T K) : Prop
    extends Track p k M S F Y where
  tested : Identifies k M p.active Y
  exact : ∀ x ∈ p.active, ∀ y, y ∈ p.group x ↔ y ∈ p.active ∧ Collinear M Y x y

theorem Track.start (S : Finset X) (k : Keys X U l) (M : Marking X T C)
    (A : C × Bool → Matrix U T K) (hc : 0 < Fintype.card C) :
    Track (Zones.start S) k M S (fun _ => ∅) A := by
  refine ⟨start_ok _ hc,fun _ h => h,?_,by simp [Zones.start]⟩
  intro x _ y hy
  rw [show y = x from mem_singleton.mp hy]
  exact Collinear.refl _ _ _

theorem Track.change [Fintype U] (h : Track p k M S F Y)
    {W W' : Finset T} (ha : Dense.State A Y F W) (ha' : Dense.State A Y' F' W')
    (hw : W ⊆ W') (hf : ∀ i, F i ⊆ F' i) :
    Track p k M S F' Y' := by
  refine ⟨h.valid,h.sub,fun x hx y hy =>
    (h.contained x hx y hy).preserve (ha.later ha' hw),?_⟩
  intro x hx
  obtain ⟨i,hi,hu⟩ := mem_biUnion.mp (h.paid hx)
  exact mem_biUnion.mpr ⟨i,k.suspects_mono hf hi,hu⟩

theorem Track.loss [Fintype U] [Fintype T] [DecidableEq T]
    (h : Track p k M S F Y) {W : Finset T} (ha : Dense.State A Y F W) :
    (S \ p.active).card ≤ Fintype.card C*2*(W.card*l)*Fintype.card C :=
  (card_le_card h.paid).trans ((cover_le h.valid _).trans
    (Nat.mul_le_mul_right _ (k.suspects_size ha.count)))

omit [Fintype X] [DecidableEq X] in
theorem row_size {D : Finset X} {x : X} (hi : Identifies k M S Y)
    (he : Look.Exact M S Y x D) : D.card ≤ Fintype.card C := by
  rw [← card_univ]
  apply card_le_card_of_injOn M.colour (fun _ _ => mem_univ _)
  intro i h₁ j h₂ h
  obtain ⟨_,hi',he'⟩ := (he i).mp h₁
  obtain ⟨_,hj',he''⟩ := (he j).mp h₂
  exact hi.unique hi' hj' (he'.symm.trans he'') h

variable {L : Matrix I T K} [Fintype I] [Fintype U] {W : Finset T}

def liveSet (p : Zones X) (k : Keys X U l) (F : C × Bool → Finset U) :=
  p.clean (k.suspects F)

theorem Track.identifies (h : Track p k M S F Y)
    (hi : Indexed k M S L A) (hw : Dense.State A Y F W) :
    Identifies k M (p.liveSet k F) Y :=
  hi.keeps hw ((clean_le _ _).trans h.sub) (h.valid.clean_disjoint _)

theorem Track.next (h : Track p k M S F Y)
    (hi : Indexed k M S L A) (hw : Dense.State A Y F W)
    {D : X → Finset X} (he : ∀ x, Look.Exact M (p.liveSet k F) Y x (D x)) :
    let q := p.refresh (k.suspects F) D
    Later p q ∧ Ready q k M S F Y := by
  intro q
  have hu : q.active = p.liveSet k F := rfl
  have hv (x) (hx : x ∈ q.active) : q.group x = D x := fresh hx
  have hn (x) (hx : x ∉ q.active) : q.group x = p.group x := stale hx
  have hit (x) (hx : x ∈ q.active) (y) :
      y ∈ q.group x ↔ y ∈ q.active ∧ Collinear M Y x y := by
    rw [hv x hx,he]
    exact and_iff_right hx
  have hp : Later p q := by
    refine ⟨clean_le _ _,?_⟩
    intro x y hy
    by_cases hx : x ∈ q.active
    · exact (hit x hx y).mpr ⟨h.valid.clean_saturated hx hy,
        h.contained x ((p.clean_le _) hx) y hy⟩
    rw [hn x hx]; exact hy
  have ht : Identifies k M q.active Y := h.identifies hi hw
  have hyd (x) (hx : x ∉ q.active) (y) (hy : y ∈ q.group x) :
      y ∉ q.active := by
    rw [hn _ hx] at hy
    exact fun he => hx (h.valid.clean_saturated he (h.valid.flip hy))
  have hq : q.Valid (Fintype.card C) := by
    constructor
    · intro x
      by_cases hx : x ∈ q.active
      · exact (hit x hx x).mpr ⟨hx,Collinear.refl _ _ _⟩
      rw [hn x hx]; exact h.valid.self _
    · intro x y hy
      by_cases hx : x ∈ q.active
      · obtain ⟨hy',he'⟩ := (hit _ hx _).mp hy
        ext z
        rw [hit _ hy',hit _ hx]
        exact and_congr_right' ⟨fun e => he'.trans e,fun e => he'.symm.trans e⟩
      · have hz := hyd x hx y hy
        rw [hn x hx] at hy
        rw [hn _ hz,hn _ hx,h.valid.same _ _ hy]
    · intro x y hy hx; exact ((hit _ hx _).mp hy).1
    · intro x
      by_cases hx : x ∈ q.active
      · rw [hv x hx]; exact row_size ht (he x)
      rw [hn x hx]; exact h.valid.size _
  exact ⟨hp,⟨hq,hp.down.trans h.sub,fun x hx y hy => ((hit x hx y).mp hy).2,
    (h.valid.lost h.paid).trans (hp.cover _)⟩,ht,hit⟩

end Rank2.Large.Zones
