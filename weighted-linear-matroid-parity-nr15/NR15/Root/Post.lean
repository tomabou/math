import NR15.Root.RouteSignals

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


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


def Window (K : Matrix I I F) (A : Cards I (Gate I F)) := traces K A

structure Post (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S T : Finset I)
    (R : Real I (Gate I F)) (A : Cards I (Gate I F)) (W : Set (I → F)) : Prop where
  closed : DNS.AllOrNone h S
  send : Offers K h ρ S R A
  forward : Through K h S T (passes K R)
  copies : Copies (traces K A)
  group : Group K h S W (traces K A)
  next : Later K W T

structure Front (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S T : Finset I)
    (R : Real I (PathList I F)) (A : Cards I (PathList I F)) (L : PathList I F) : Prop where
  lane : Lane K h ρ S T R A
  test : Signals L A
  seen : ∀ f, Saturated K h f → Known K L f T
  apart : Disjoint S T
  closed : DNS.AllOrNone h T

theorem Front.initial (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) :
    Front K h ρ ∅ univ (singleton (skip I F)) [skip I F] [] :=
  ⟨begin _ _ _ _,Signals.start I F,fun _ _ => known_start _ _,disjoint_empty_left _,
    fun _ _ _ _ => mem_univ _⟩

variable {W : Set (I → F)}

theorem Front.add (m : DNS.Spine.Stars K h) (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W)
    (t : T ≠ univ) (d : Disjoint T U) :
    Front K h ρ (S ∪ T) U (pairs (·++·) Rₚ (passes K R))
      (zip (·++·) Uₚ (options K A)) (L++traces K A) := by
  have e : (T ∪ U) \ T = U := by
    ext i
    rw [mem_sdiff,mem_union]
    have p : i ∈ U → i ∉ T := fun q w => disjoint_left.mp d w q
    tauto
  have n : DNS.AllOrNone h U := by
    intro i q j p
    exact (mem_union.mp (a.closed _ (mem_union_right _ q) _ p)).resolve_left
      fun w => disjoint_left.mp d (b.closed _ w _ p.symm) q
  refine ⟨a.lane.add b.send b.forward b.closed n
    (a.apart.mono_right subset_union_left) d,a.test.zip (copies b.copies),?_,
    disjoint_union_left.mpr ⟨a.apart.mono_right subset_union_right,d⟩,n⟩
  intro f c
  have p : Later K W ((T ∪ U) \ T) := e.symm ▸ b.next
  have y := (a.seen _ c).extend m c b.group subset_union_left t p
  rwa [e] at y

theorem Front.finalize (a : Front K h ρ S (T ∪ U) Rₚ Uₚ L)
    (b : Post K h ρ T U R A W) :
    Client h ρ (pairs fold Rₚ R) TestRows (zip fold Uₚ A) :=
  Flag.finalize a.lane.order b.send (fun _ _ m => (a.lane.legal _ _ m).1)
    a.lane.area b.closed (a.apart.mono_right subset_union_left)

end NR15.Root.Flag
