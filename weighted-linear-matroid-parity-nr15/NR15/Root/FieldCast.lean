import NR15.Root.FieldTransfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Fieldwork
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {S T U Q R X Y Z : Finset I}
    {h k : I → I} {ρ : I → ℕ} {i j l : I}
    {x y f g : I → F}

variable {D : Finset T} {c : I → F}
theorem Yard.cast {A : Flag.Sequence T F} (s : Yard K h T)
    (st : Stars (within T K) (owner s.all s.idem))
    (b : Normal (within T K) (owner s.all s.idem) D (cut T c) (here T ρ) A) :
    Normal K h (castOut D) c ρ (A.map liftNote) := by
  have l : Flag.Ordered _ _ _ A := b
  have e (g : I → F) (V : Finset T) :
      Won (Realizes (within T K) (owner s.all s.idem) D (cut T c)) (cut T g) V ↔
      Won (Realizes K h (castOut D) c) g (castOut V) := by
    rw [won_iff st,cast_live,cast_hit,s.win (sub_out _)]
  have t (g : I → F) (V : Finset I) (m : Won (Realizes K h (castOut D) c) g V) :
      ∃ X, castOut X = V ∧
        Won (Realizes (within T K) (owner s.all s.idem) D (cut T c)) (cut T g) X := by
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
      _ (cast_weak s.all s.idem o') q)


theorem Yard.normal (d : Yard K h S) {A : Flag.Sequence S F}
    (p : Normal (within S (mask K h)) (owner d.all d.idem) univ
      (Schur.cut S f) (here S ρ) A) : Normal K h S f ρ (A.map liftNote) := by
  have n := d.masked.cast d.stars p
  rw [cast_full] at n
  exact d.same.symm.normal n

theorem Yard.full (d : Yard K h S)
    (l : Filled K h S f) (p : Flag.End S f x) :
    Saturated (within S (mask K h)) (owner d.all d.idem) (Schur.cut S f) := by
  have a := filled_restrict (d.same.fill l) (Subset.refl S) d.all d.idem
  have e : castIn S S = univ := by
    ext i
    simp [i.property]
  rw [e] at a
  exact saturated a (p:=Schur.cut S x)
    ⟨fun _ m => False.elim (m (mem_univ _)),(dot_cut p.on f).symm.trans p.norm⟩

end NR15.Root.Fieldwork
