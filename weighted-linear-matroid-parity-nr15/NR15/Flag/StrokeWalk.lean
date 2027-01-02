import NR15.Flag.StrokeUnique
import NR53.UncutVolume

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

structure Board (A : Matrix (Fin n) (Fin n) F) (f : Fin n → Fin n)
    (x : Cabinet F) (v : Grid F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  rect : Rect x v K
  data : Uncut A f (piles n x) (currentPin n x) (entries n x) K M

theorem Board.view (b : Board A f x v K M) (h : Stacked R x P) :
    Uncut A f (piles n x) (Wedge.home R) D.B K M := by
  obtain ⟨a,d⟩ := Phys.printed (z:=x) h.root.data
  rw [← a,← d]
  exact b.data

theorem Board.after (b : Board A f x v K M) (w : Front.Walk R x P y) :
    ∃ v' K' M', Board A f y v' K' M' := by
  induction w generalizing v K M with
  | stop => exact ⟨_,_,_,b⟩
  | @step U H _ D R x y P l t ih =>
    obtain ⟨N,h,_⟩ := event l (b.view l.state)
    obtain ⟨a,d⟩ := Phys.printed (z:=hopBack x) l.next.root.data
    rw [← a,← d] at h
    exact ih ⟨step_rect l b.rect,h⟩

def offsetGrid (W : Grid F) : Grid F := fun i j => W (i+1) (j+1)

theorem Board.shift (b : Board A f x v K M) (w : Front.Walk R x P y) (e : y = conclude x)
    {g : Cabinet F} (c : Uncut.Completed A f x (g,W)) :
    ∃ K' M', Board A f y (offsetGrid W) K' M' := by
  subst y
  obtain ⟨u,J,N,h⟩ := b.after w
  obtain ⟨U',H',inst,D',R',P',K',M',a,z,g⟩ := c.table
  have l := table (h.view a) z
  refine ⟨J,N,⟨h.rect.1,h.rect.2.1,?_⟩,h.data⟩
  rw [l]
  exact g.value

variable [NeZero n]

theorem Board.stage [Fintype H] (b : Board A f x v K M) (h : Stacked R x P)
    (d : ∀ i, TrueDepth (piles n x i)) (l : Veil.Anchored f x)
    (a : ∀ i, f (f i) = f i) :
    Veil.StageAt ⟨f,a,leafPrice n x⟩ (fun _ => (0:Fin n)) x v K M := by
  have g := b.view h
  have p := (Phys.printed (z:=x) h.root.data).1
  refine ⟨b.rect,Middle.Proper.known h.root.data,⟨U,H,‹_›,‹_›,D,R,
    Panel.ready h g b.rect.1 d,p,fun _ _ _ => rfl⟩,?_,l,fun _ _ => rfl⟩
  intro i j _ e m
  rw [p] at e
  rw [g.exterior e] at m
  exact h.root.pair _ _ m

theorem Board.anchor (b : Board A f x v K M) (h : Stacked R x P)
    (w : Front.Walk R x P y) (d : ∀ i, TrueDepth (piles n x i))
    (l : Veil.Anchored f x) (a : ∀ i, f (f i) = f i) :
    Veil.Anchored f y ∧ Veil.Payments f (leafPrice n y) (leafPrice n x) ∧
    ∀ i, |leafPrice n y i - leafPrice n x i| ≤ (leftTime x:ℤ) :=
  Veil.walk_price w (b.view h) d l a

end NR15.Flag.Stroke
