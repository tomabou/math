import NR15.Root.ExtendLane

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


def Signals (u : List (Gate I F)) (A : Cards I (PathList I F)) :=
  ∀ f g x y, Miss u f g x y ↔ ∀ v ∈ A, probe v.1 f g x y = 0

theorem probe_scale (L : List (Gate I F)) (d f x y : I → F) (r : F) :
    probe L d (r • f) x y = r*probe L d f x y := by
  simpa using probe_sub L d f x y f r 0

theorem probe_repeat (L : List (Gate I F)) (f g x y : I → F) (u v : Gate I F)
    (d : u.1 = v.1 ∨ u.2 = v.2) (a : probe (u::L) f g x y = 0)
    (b : probe (v::L) f g x y = 0) : probe (u::v::L) f g x y = 0 := by
  obtain ⟨i,j⟩ := u
  obtain ⟨k,l⟩ := v
  change i = k ∨ j = l at d
  rw [probe_cons] at a b
  rw [probe_cons,probe_cons,row]
  rcases d with rfl|rfl
  · rw [eval,self,zero_smul,sub_zero,probe_scale,b,mul_zero]
  rw [probe_sub,a,probe_same,mul_zero,mul_zero,sub_zero]

def Copies (L : List (Gate I F)) :=
  ∀ u ∈ L, ∀ v ∈ L, u.1 = v.1 ∨ u.2 = v.2

theorem Copies.sub (t : Copies L) (m : M.Sublist L) : Copies M :=
  fun _ a _ b => t _ (m.subset a) _ (m.subset b)

theorem Copies.probe (t : Copies L)
    (a : ∀ v ∈ L, Flag.probe [v] f g x y = 0) (m : L ≠ []) :
    Flag.probe L f g x y = 0 := by
  induction L using WellFounded.induction (measure List.length).wf with
  | h L ih =>
    cases L with
    | nil => contradiction
    | cons u L =>
      cases L with
      | nil => exact a _ List.mem_cons_self
      | cons v L =>
        have h (M : List (Gate I F)) (w : M.Sublist (u::v::L)) (n : M.length < (u::v::L).length)
            (l : M ≠ []) : Flag.probe M f g x y = 0 :=
          ih M n (t.sub w) (fun _ y => a _ (w.subset y)) l
        exact probe_repeat _ _ _ _ _ _ _ (t _ (by simp) _ (by simp))
          (h _ (.cons_cons u (.cons v (.refl _))) (by simp) (by simp))
          (h _ (.cons u (.refl _)) (by simp) (by simp))

def sent (K : Matrix I I F) (v : Gate I F) : Gate I F := (v.1,emits K v.2)
def traces (K : Matrix I I F) (A : Cards I (Gate I F)) :=
  A.map fun v => sent K v.1

theorem copies (t : Copies (traces K A)) :
    Signals (traces K A) (options K A) := by
  intro f g x y
  constructor
  · intro m v n
    rcases List.mem_append.mp n with u|u
    · obtain ⟨w,p,rfl⟩ := List.mem_map.mp u
      exact m [sent K w.1] (List.singleton_sublist.mpr (List.mem_map.mpr ⟨_,p,rfl⟩))
    rw [List.mem_singleton.mp u]
    exact m [] (List.nil_sublist _)
  intro v M m
  by_cases y₁ : M = []
  · subst M
    exact v _ (List.mem_append_right _ List.mem_cons_self)
  apply (t.sub m).probe _ y₁
  intro w n
  obtain ⟨z,p,rfl⟩ := List.mem_map.mp (m.subset n)
  exact v _ (List.mem_append_left _ (List.mem_map.mpr ⟨z,p,rfl⟩))

end NR15.Root.Flag
