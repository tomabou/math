import NR15.Root.SeatAdmit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Seat
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Roll NR15.Root.Booth NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

open DNS DNS.Spine
open NR15.Root.Index (Schema device)
variable {v₁ : Seed F} {f₁ : Mem F} {pre : Leads F} {C : Wires.Code F}
    {Δ : Mem F × Grid F} {j₀ k₀ : I}


variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)} {l₀ : Section I F} {U₁ : List I}

variable {x : Desk} {y : Rows I F} {q₀ : Bool × ℤ}
local notation "venue" => rack x y q₀
local notation "posts" => Ico 2 (Prod.fst x)

variable (a₀ : Aligned x y)

variable {L L' : List (Section I F)} {A A' : Block I F}



open Schur
open NR15.Flag.Ordered.TF (emitted)
variable {B₀ : Wires.Result F} {C₀ : Wires.Flagged F} {P P₁ P₂ : Leads F}
  {i₀ : I} {ℓ : Lamp} {E : Sequence I F}

variable (s₁ : Stars K owner) (o₀ : AllOrNone owner T)
    {E₀ : Sequence T F} {q₁ : T → T → F} {out : Package F}
local notation "core" => Spine.owner o₀ (Stars.idem s₁)
local notation "raised" => List.map liftNote E₀

theorem independent_lift (t : LinearIndependent F (emitted E₀)) :
    LinearIndependent F (emitted raised) := by
  let f : (I → F) →ₗ[F] (↥T → F) := ⟨⟨cut T,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  apply LinearIndependent.of_comp f
  let p : Fin (raised).length → Fin E₀.length := fun i => ⟨i,by simpa using i.isLt⟩
  have u : Function.Injective p := fun _ _ e => Fin.ext (congrArg (fun z : Fin E₀.length => z.val) e)
  rw [show f ∘ emitted raised = emitted E₀ ∘ p by
    ext i j
    simp [f,emitted,Function.comp,p,List.get_eq_getElem,liftNote]
    exact congrFun (cut_extend T (E₀[i.val].1)) j]
  exact t.comp p u

include s₁ o₀

theorem touched_cast (Q : Finset T) (e : I → ℕ) :
    (Wires.touched owner (castOut Q)).image e = (Wires.touched core Q).image (here T e) := by
  ext i
  simp only [Wires.touched,mem_image,mem_filter]
  constructor
  · rintro ⟨j,⟨u,h⟩,rfl⟩
    obtain ⟨j,w,rfl⟩ := mem_image.mp u
    exact ⟨j,⟨w,fun z => h (congrArg Subtype.val z)⟩,rfl⟩
  rintro ⟨j,⟨u,h⟩,rfl⟩
  exact ⟨j.val,⟨mem_image_of_mem _ u,fun z => h (Subtype.ext z)⟩,rfl⟩

theorem lower (v : Accepted (within T K) core (cut T f) (here T ρ) ∅ (here T χ) E₀)
    (i : I) :
    Typed K owner ρ (.first T i f) ((raised).map (rename (frame (axis F i)))) := by
  refine .lower ?_ ?_ (independent_lift v.independent) ?_
  · simpa only [cast_full] using (Normal.cast s₁ v.normal)
  · simpa only [cast_full] using (LexNormal.cast s₁ v.flag)
  rw [List.length_map,v.size,Fintype.card_coe]

omit s₁ o₀ in
theorem safe_cast (v : Wires.Correct (here T e) (here T χ) (here T price) a E₀ B₀)
    (less : ∀ j, e j < a) :
    Safe e χ a (Wires.next B₀) (parallel B₀) :=
  ⟨less,v.le,(secured v (fun j => less j.val)).guard⟩

end NR15.Root.Seat
