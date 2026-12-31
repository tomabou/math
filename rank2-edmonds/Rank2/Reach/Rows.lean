import Rank2.Reach.Project

/-! Short generators of the whole space of annihilating rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

variable {P : Plan m} {l : Fin m} {Y : Matrix (Line m) (Line m) K} {v : Line m → K}

def cut (v : T → K) (s : Support m) (r : T) : K := if s r.1 then v r else 0

theorem cut_row (A : Matrix I T K) (s : Support m) (p : I) :
    cut (A.row p) s = (A * mask s K).row p := by
  funext r
  cases e : s r.1 <;> simp [cut,mask,Matrix.mul_diagonal,e]

theorem rebuild (P : Plan m) (v : T → K) :
    v = (∑ l, cut v (P.slice l)) +
      ∑ r : T, if P.active r.1 then 0 else v r • Pi.single r 1 := by
  funext r
  rw [Pi.add_apply,Finset.sum_apply,Finset.sum_apply,Finset.sum_eq_single (P.label r.1)]
  · rw [Finset.sum_eq_single r]
    · cases e : P.active r.1 <;> simp [Plan.slice,cut,e]
    · intro j _ hj
      split <;> simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  · intro l _ hl
    simp [Plan.slice,cut,Ne.symm hl]
  · simp


theorem single_silent (r : T) (hr : ∀ q, genR B D r q = 0) :
    Silent (replicateRow Unit (Pi.single r 1)) B D := by
  let f := liftHom m K
  have e : (replicateRow Unit (Pi.single r (1 : K))).map f =
      replicateRow Unit (Pi.single r 1) := by
    ext p i
    by_cases hi : i = r
    · simp [hi]
    · simp [Pi.single_eq_of_ne hi]
  change (replicateRow Unit (Pi.single r _)).map f *
    res (B.map f) (scales (vars m K)) * D.map f = 0
  rw [e,Matrix.mul_assoc,← to_inR (good B)]
  ext p q
  rw [Matrix.mul_apply,Finset.sum_eq_single r]
  · have he : inR (B.map f) (D.map f) (vars m K) r q = 0 := hr q
    simp [scales]
    exact Or.inr he
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

theorem short_row (A : Matrix I T K) (s : Support m) (p : I)
    (h : (A * mask s K) * Y = 0) :
    cut (A.row p) s ∈ Submodule.span K (ShortRows A Y) := by
  apply Submodule.subset_span
  rw [cut_row]
  refine ⟨?_,Or.inr ⟨s,p,rfl⟩⟩
  ext u t
  exact congrArg (fun M : Matrix I T K => M p t) h

def extra (A : Matrix I T K) (v : T → K) := Matrix.fromRows A (Matrix.replicateRow Unit v)

theorem extra_live (h : Live A) (v : T → K) : Live (extra A v) := by
  intro i hi
  apply h i
  ext p u
  exact congrArg (fun M : Matrix (I ⊕ Unit) (Fin 2) _ => M (.inl p) u) hi

theorem cut_small (h : Live A) (hh : Narrow (extra A v) s)
    (hz : (extra A v * mask s K) * Y = 0) :
    cut v s ∈ Submodule.span K (ShortRows A Y) := by
  by_cases he : ∃ i, s i = true
  · obtain ⟨i,hi⟩ := he
    obtain ⟨u,hu⟩ := live_witness h i
    obtain ⟨p,hp⟩ := Function.ne_iff.mp hu
    change A p (i,u) ≠ 0 at hp
    have h₁ : (A * mask s K) * Y = 0 := by
      ext a r
      have hw := congrArg (fun M : Matrix (I ⊕ Unit) T K => M (.inl a) r) hz
      simpa [extra,Matrix.fromRows_mul] using hw
    have h₂ : cut v s = (v (i,u) / A p (i,u)) • cut (A.row p) s := by
      funext r
      cases e : s r.1
      · simp [cut,e]
      · have h₃ : A p (i,u)*v r = v (i,u)*A p r :=
          hh i r.1 hi e u r.2 (Sum.inl p) (Sum.inr ())
        simp only [cut,e,ite_true,Pi.smul_apply,smul_eq_mul,Matrix.row_apply]
        rw [div_mul_eq_mul_div,eq_div_iff hp,mul_comm,h₃]
    rw [h₂]
    exact Submodule.smul_mem _ _ (short_row A s p h₁)
  · have he' : cut v s = 0 := by
      funext r
      simp [cut,show s r.1 = false by exact Bool.eq_false_iff.mpr (fun hr => he ⟨_,hr⟩)]
    rw [he']; exact Submodule.zero_mem _


theorem short_span (h : Live A) (ht : TestMatrix B D Y) (ha : A*Y = 0)
    (hv : replicateRow Unit v * Y = 0) : v ∈ Submodule.span K (ShortRows A Y) := by
  have hu : extra A v * Y = 0 := by
    rw [extra,Matrix.fromRows_mul,ha,hv]
    ext (p|p) j <;> simp
  have hs := (ht _ _).mp hu
  obtain ⟨P,hp⟩ := hs.pattern
  rw [rebuild P v]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro l _
    exact cut_small h (narrow hp l) ((ht _ _).mpr (classes hs hp l).left)
  · apply Submodule.sum_mem
    intro r _
    cases e : P.active r.1
    · simp only [Bool.false_eq_true,ite_false]
      apply Submodule.smul_mem
      apply Submodule.subset_span
      refine ⟨(ht _ _).mpr (single_silent r ?_), Or.inl ⟨_,rfl⟩⟩
      exact hp.inactive_right (genLive (extra_live h v) B) e r.2
    · simp

theorem structure_proof : Structure where
  split h ha hs := (separate h ha hs).right
  cross h ha hs hx hr := (separate h ha hs).cross hx hr
  rows h ht ha _ hv := short_span h ht ha hv

end Rank2.Reach
