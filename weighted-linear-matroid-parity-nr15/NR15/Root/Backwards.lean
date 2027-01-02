import NR15.Root.JoinDealer

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


abbrev PathList (I F : Type) := List (Gate I F)

/-- Compress a fixed suffix. The two-column test still has two columns. -/
def fold : PathList I F → Gate I F → Gate I F
  | [], a => a
  | v::L, a =>
    let b := fold L a
    (v.1,row b.1 b.2 v.2)

theorem turn (f g x y a b : I → F) :
    det b (row f g a) x y = det f g a (row x y b) := by
  simp only [det,row,dotProduct_sub,sub_dotProduct,dotProduct_smul,
    smul_dotProduct,smul_eq_mul]
  rw [dotProduct_comm b x,dotProduct_comm b y]
  ring

theorem fold_eq (L : PathList I F) (f g : I → F) (v : Gate I F) :
    det f g (fold L v).1 (fold L v).2 = probe L f g v.1 v.2 := by
  induction L generalizing f g with
  | nil => rfl
  | cons w L ih =>
    exact (turn _ _ _ _ _ _).symm.trans (ih _ _)

def TestRows : Tests (Gate I F) := fun p => ∃ f g, ∀ q, p q ↔ det f g q.1 q.2 ≠ 0
def TestPath : Tests (PathList I F) :=
  fun p => ∃ f g x y, ∀ L, p L ↔ probe L f g x y ≠ 0

theorem blend_tail (I F : Type) [Fintype I] [Field F] [DecidableEq F] [DecidableEq I] :
    Blend (fold (I:=I) (F:=F)) TestPath TestRows TestRows := by
  constructor
  · rintro p ⟨f,g,a⟩ v
    exact ⟨f,g,v.1,v.2,fun L => (a (fold L v)).trans (by rw [fold_eq])⟩
  rintro p ⟨f,g,a⟩ L
  exact ⟨_,_,fun v => (a (fold L v)).trans (by rw [fold_eq]; rfl)⟩

theorem blend_path (I F : Type) [Fintype I] [Field F] [DecidableEq F] [DecidableEq I] :
    Blend (fun L M : PathList I F => L++M) TestPath TestPath TestPath := by
  constructor
  · rintro p ⟨f,g,x,y,a⟩ M
    refine ⟨f,g,(fold M (x,y)).1,(fold M (x,y)).2,fun L => (a _).trans ?_⟩
    rw [probe,visit_append,probe,fold_eq]
    rfl
  rintro p ⟨f,g,x,y,a⟩ L
  refine ⟨(visit L f g).1,(visit L f g).2,x,y,fun M => (a _).trans ?_⟩
  rw [probe,visit_append]
  rfl

def transit (K : Matrix I I F) (v : Gate I F) : PathList I F := [(v.1,emits K v.2)]

def frame (p : I → F) (x : I → F) : Gate I F := (x,p)

theorem frame_test {P : Gate I F → Prop} (h : TestRows P) (p : I → F) :
    Score (P ∘ frame p) := by
  obtain ⟨f,g,t⟩ := h
  exact ⟨row f g p,fun x => (t (x,p)).trans (by dsimp; rw [eval,flip,neg_eq_zero])⟩

theorem track_test {P : PathList I F → Prop} (h : TestPath P)
    (K : Matrix I I F) (p : I → F) :
    Score ((P ∘ transit K) ∘ frame p) := by
  obtain ⟨f,g,x,y,t⟩ := h
  refine ⟨row f g (row x y (emits K p)),fun z =>
    (t (transit K (z,p))).trans ?_⟩
  change det (emits K p) (row f g z) x y ≠ 0 ↔ _
  rw [turn,eval,flip,neg_ne_zero]

end NR15.Root.Flag
