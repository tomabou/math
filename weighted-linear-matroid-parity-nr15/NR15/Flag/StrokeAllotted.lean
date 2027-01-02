import NR15.Flag.LeafFinal
import NR15.Flag.LeafRanks
import NR15.Flag.StrokeWalk
import NR53.WindowOrdinary
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Stroke
open NR53 Finset Matrix Skew Skew.Hubs Wedge Phys Front
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle
open scoped Classical
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U]
    {n j k : ℕ} {D : Family F (Fin n) U} {R : Hubs D H}
    {P : H → FamilyOut F (Fin n)} {i o : Fin n}
    {A B C K J : Matrix (Fin n) (Fin n) F}
    {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
    {x y : Cabinet F} {v W : Grid F}
    {f a : Fin n → Fin n} {L : Set (Fin n)}
    {p p' : Fin n → Pile F} {u u' : Fin n → Fin n → F}
    {d e : Plate F n}


open NR53.Branched NR53.Branched.Rescan.Period Phys.Uncut Phys.Uncut.Timeline
variable {I : Type*} {δ : ℝ} {Z : I → Cabinet F} {V : I → RankedGrid F}
    {n₁ K₁ N₁ s₁ M₁ : I → ℕ}
    {C₁ : (i : I) → Matrix (Fin (n₁ i)) (Fin (n₁ i)) F}
    {r₁ : (i : I) → Fin (n₁ i) → Fin (n₁ i)}

theorem Board.shift_layer (b : Board A f x v K M) (w : Front.Walk R x P y) (e : y = conclude x)
    {g : Cabinet F} (c : Uncut.LayerCompleted A f x (g,W)) :
    ∃ K' M', Board A f y (offsetGrid W) K' M' := by
  subst y
  obtain ⟨u,J,N,h⟩ := b.after w
  obtain ⟨U',H',inst,D',R',P',K',M',a,z,g⟩ := c.table
  have l := table (h.view a) z
  refine ⟨J,N,⟨h.rect.1,h.rect.2.1,?_⟩,h.data⟩
  rw [l]
  exact g.value


def Allotted (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n)
    (z : Cabinet F) (f : RankedGrid F) : Prop :=
  ∃ (U H : Type) (_ : Fintype U) (D : Family F (Fin n) U) (R : Hubs D H)
    (P : H → FamilyOut F (Fin n)), ∃ C M,
    Stacked R z P ∧ Layered n z ∧ Track.LayerEntry n z f.2 ∧
      Uncut A root (piles n z) (Wedge.home R) D.B C M ∧ Depicts z.1.1.1.1.1.2 C D.c f.1

theorem Allotted.fair {u : RankedGrid F} (a : Allotted n A f x u) :
    Extra.LayerPrepared n x u := by
  obtain ⟨U,H,inst,D,R,P,C,M,a⟩ := a
  exact ⟨U,H,inst,D,R,P,A,f,C,M,a⟩

theorem paid_move (d : 0 < δ)
    (e : ∀ i, Allotted (n₁ i) (C₁ i) (r₁ i) (Z i) (V i))
    (fit : ∀ i, Padding (Z i).1.1.1.1.1.2 (n₁ i) (K₁ i) (N₁ i) (s₁ i)) :
    ∃ Y : I → Cabinet F × Grid F,
      Paid F (fun i => arguments (Z i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i)) Y
        (fun i => moveTime δ (K₁ i) (N₁ i) (s₁ i) (Timeline.steps (Z i))) ∧
      ∀ i, LayerCompleted (C₁ i) (r₁ i) (Z i) (Y i) := by
  obtain ⟨p,c,_,h⟩ := long_move_events_layer F d
  let X := fun i => arguments (Z i) (n₁ i) (K₁ i) (N₁ i) (s₁ i) (V i)
  have q (i) : LayerCompleted (C₁ i) (r₁ i) (Z i) (p.run (X i)).1 ∧
      ((p.run (X i)).2:ℝ) ≤ c * moveTime δ (K₁ i) (N₁ i) (s₁ i) (Timeline.steps (Z i)) := by
    obtain ⟨U,H,inst,D,R,P,B,M,a,b,j,u,v⟩ := e i
    obtain ⟨w,⟨eq,y,k⟩,_⟩ := h (fit i) a b j u v
    change p.run (X i) = w at eq
    rw [eq]
    exact ⟨y,k⟩
  exact ⟨fun i => (p.run (X i)).1,⟨p,c,fun i => ⟨rfl,(q i).2⟩⟩,fun i => (q i).1⟩

end NR15.Flag.Stroke
