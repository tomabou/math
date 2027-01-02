import NR15.Root.Location

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

variable {J₁ J₂ J₃ : Net.Plan}

variable {w : Sheet F} {k₀ : I}

variable {A₀ B₀ C₀ : Sequence I F} {u₀ : Note I F}

variable {f₀ : I → F} {ρ : I → ℕ} {D₁ E₁ : Sequence I F}
  {C : Block I F} {l₀ : I} {u U₁ : List I}
  {Rₚ : Real I (PathList I F)} {Uₚ : Cards I (PathList I F)} {T₁ : PathList I F}

open NR15.Flag.Ordered.TF (priorSpan emitted Delivery Primary Finishes)
open Submodule

structure Contribution (K : Matrix I I F) (h : I → I) (f : I → F)
    (W : Sequence I F) (k : I) (p : Fin W.length) (q : I → F) (l₀ : F) : Prop where
  row : emitted W p = axis F k + l₀ • q
  clear : q k = 0
  present : l₀ ≠ 0 → Delivery W p k q l₀
  final : l₀ ≠ 0 → Finishes K h f W k

structure Stamp (K : Matrix I I F) (h : I → I) (f : I → F)
    (W : Sequence I F) (k : I) (p : Fin W.length)
    (y z : Sheet F) (i j : ℕ) (v : ℕ → I → F) (a b : ℕ) : Prop where
  lower : a ≤ p.val
  upper : p.val < a + b
  center : Primary W k p
  single : ∀ l : Fin W.length, l ≠ p → emitted W l k = 0
  result : Clear y z j (y.link i) →
    ∃ l₀, Contribution K h f W k p (v (y.link i)) l₀ ∧
      (l₀ ≠ 0 → y.link i ∈ z.lead ∧ y.ink (y.link i) = y.ink j)

theorem unique_point (q : A₀ = B₀ ++ u₀ :: C₀) (p : Fin A₀.length)
    (l : p.val = B₀.length) (m : Lost (axis F k₀) B₀) (e : Lost (axis F k₀) C₀)
    (i : Fin A₀.length) (t : i ≠ p) : emitted A₀ i k₀ = 0 := by
  subst A₀
  have b : (B₀ ++ u₀::C₀).get i ∈ B₀ ∨ (B₀ ++ u₀::C₀).get i ∈ C₀ := by
    rcases lt_or_gt_of_ne (show i.val ≠ B₀.length from
      fun h => t (Fin.ext (h.trans l.symm))) with h|h
    · rw [List.get_eq_getElem,List.getElem_append_left h]
      exact .inl (List.getElem_mem _)
    · right
      rw [List.get_eq_getElem,List.getElem_append_right h.le]
      obtain ⟨k,d⟩ := Nat.exists_eq_succ_of_ne_zero (show i.val - B₀.length ≠ 0 by omega)
      simp only [d,List.getElem_cons_succ]
      exact List.getElem_mem _
  have r := b.elim (m _) (e _)
  rwa [dotProduct_comm,dot_axis] at r

theorem Seat.stamp (s : Seat v₀ j y z i k₀ A₀ B₀ C₀)
    (foot : Foot K h f₀ (A₀ ++ B₀) k₀)
    (full : D₁ = A₀ ++ (B₀ ++ C₀)) (c : v₀ (y.link i) k₀ = 0)
    (u : y.link i ∈ z.lead → v₀ (y.link i) ∉ covered (A₀ ++ B₀)) :
    ∃ p, Stamp K h f₀ D₁ k₀ p y z i j v₀ A₀.length B₀.length := by
  obtain ⟨P,v,Q,b,l,w,m,r⟩ := s
  have t : D₁ = (A₀++P) ++ v :: (Q ++ C₀) := by simp [full,b]
  let p : Fin D₁.length := ⟨(A₀++P).length,by rw [t]; simp⟩
  refine ⟨p,by simp [p],by simp [p,b],primary t p rfl l w,
    unique_point t p rfl l m,?_⟩
  intro h₀
  obtain ⟨r₀,d,g⟩ := r h₀
  have a : emitted D₁ p = axis F k₀ + (-r₀) • v₀ (y.link i) := by
    rw [emitted,(locate t p rfl).2,d,neg_smul,sub_eq_add_neg]
  have visible (v : r₀ ≠ 0) : v₀ (y.link i) ∉ covered (A₀++P) := by
    have e := u (g v).2.1
    rw [b,← List.append_assoc] at e
    exact fun h => e (splice _ h)
  refine ⟨-r₀,⟨a,c,fun n => delivery t p rfl (neg_ne_zero.mp n) c
    (visible (neg_ne_zero.mp n)) d,?_⟩,fun n =>
      ⟨(g (neg_ne_zero.mp n)).2.1,(g (neg_ne_zero.mp n)).1⟩⟩
  intro n
  have n' := neg_ne_zero.mp n
  intro E x B e f q l₁ u₁ j₁
  obtain ⟨e₁,e₂,_⟩ := unique_hit (t.symm.trans e) l f (by rw [w]; exact one_ne_zero) q
  subst E x
  rw [b,(g n').2.2] at foot
  exact foot _ (lost_snoc u₁ j₁)

end Sheet
end Symbol
end NR15.Root.Flag
