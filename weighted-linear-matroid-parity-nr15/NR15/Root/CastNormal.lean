import NR15.Root.CastHit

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

open DNS.Spine DNS
variable {D E : Finset T} {u v w₀ : ↥T → F} {o : AllOrNone h T}
  {a₀ : ∀ i, h (h i) = h i}

theorem cast_space (o : AllOrNone h T) (a₀ : ∀ i, h (h i) = h i)
    (m : u ∈ Space (within T K) (owner o a₀) D (cut T c)) :
    extend T u ∈ Space K h (castOut D) c := by
  intro g l
  rw [cast_dot]
  apply m
  exact fun Q q t => l _ (cast_live.mp q) (cast_hit.mp t)

theorem cast_end (t : End D (cut T c) u) :
    End (castOut D) c (extend T u) :=
  ⟨cast_on t.on,(cast_dot ..).trans t.norm⟩

theorem cut_slice (a : x ∈ slice (castOut D) c) : cut T x ∈ slice D (cut T c) :=
  ⟨cast_cut a.1,(dot_cut (a.1.mono (sub_out _)) c).symm.trans a.2⟩

theorem cast_filled (p : Filled (within T K) (owner o a₀) D (cut T c)) :
    Filled K h (castOut D) c := by
  intro g l x m
  rw [dot_cut (m.1.mono (sub_out _))]
  exact p _ (fun _ q t => l _ (cast_live.mp q) (cast_hit.mp t)) _ (cut_slice m)

theorem filled_restrict (p : Filled K h S c) (m : S ⊆ T) (o : AllOrNone h T)
    (a₀ : ∀ i, h (h i) = h i) :
    Filled (within T K) (owner o a₀) (castIn T S) (cut T c) := by
  intro g l y b
  have s := cast_on b.1
  rw [cast_image m] at s
  rw [← cut_extend T g,← cast_dot]
  apply p
  · intro X x t
    apply l (castIn T X)
    · rwa [cast_live,cast_image m,cast_image (x.1.trans m)]
    rw [← cut_extend T g,cast_hit,cast_image (x.1.trans m)]
    exact t
  exact ⟨s,(cast_dot ..).trans b.2⟩

def liftNote (v : Note T F) : Note I F := (extend T v.1,castOut v.2)
theorem lost_lift {A : Sequence T F} (a : Lost g (A.map liftNote)) : Lost (cut T g) A :=
  fun v m => (cast_dot ..).symm.trans (a _ (List.mem_map.mpr ⟨v,m,rfl⟩))

theorem Normal.cast {A : Sequence T F} (s : Stars K h)
    (b : Normal (within T K) (owner o s.idem) D (cut T c) (here T ρ) A) :
    Normal K h (castOut D) c ρ (A.map liftNote) := by
  have l : Ordered _ _ _ A := b
  have e (g : I → F) (V : Finset T) :
      Won (Realizes (within T K) (owner o s.idem) D (cut T c)) (cut T g) V ↔
      Won (Realizes K h (castOut D) c) g (castOut V) := by
    rw [won_iff (s.restrict o),cast_live,cast_hit,won_iff s]
  have t (g : I → F) (V : Finset I) (m : Won (Realizes K h (castOut D) c) g V) :
      ∃ X, castOut X = V ∧
        Won (Realizes (within T K) (owner o s.idem) D (cut T c)) (cut T g) X := by
    have h := cast_image (m.hit.1.1.trans (sub_out _))
    exact ⟨_,h,(e _ _).mpr (h.symm ▸ m)⟩
  constructor
  · intro g u X m
    obtain ⟨V,_,q⟩ := t _ _ m
    exact l.skip _ (lost_lift u) V q
  · intro P v M a
    obtain ⟨B,D,y,rfl,w⟩ := List.map_eq_append_iff.mp a
    cases D with
    | nil => simp at w
    | cons z N =>
      simp only [List.map_cons,List.cons.injEq] at w
      obtain ⟨rfl,rfl⟩ := w
      intro g p n
      exact (e _ _).mp (l.found _ _ _ y _ (lost_lift p)
        (mt ((cast_dot ..).trans ·) n))
  intro P v M a
  obtain ⟨B,D,y,rfl,w⟩ := List.map_eq_append_iff.mp a
  cases D with
  | nil => simp at w
  | cons z N =>
    simp only [List.map_cons,List.cons.injEq] at w
    obtain ⟨rfl,rfl⟩ := w
    intro g p n V o' m
    obtain ⟨X,rfl,q⟩ := t _ _ m
    exact congrArg castOut (l.forward _ _ _ y _ (lost_lift p) (mt ((cast_dot ..).trans ·) n)
      _ (cast_weak o s.idem o') q)

end NR15.Root.Flag
