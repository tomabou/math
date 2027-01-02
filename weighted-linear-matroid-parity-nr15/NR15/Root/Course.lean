import NR15.Root.Advanced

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

inductive Course (X D : Finset ℕ) : Sheet F → Net.Plan → Sheet F → Log F → Prop where
  | endAt {x : Sheet F} (g : Good X x) (b : x.live ⊆ D) : Course X D x [] x []
  | step {x y z : Sheet F} {i j : ℕ} {J : Net.Plan} {L M : Log F}
      (g : Good X x) (b : x.live ⊆ D) (a : Advanced X D x i j y L)
      (t : Course X D y J z M) :
      Course X D x ((i,j)::J) z (raises {i} L ++ M)

theorem course (g : Good X x) (m : Named x D J) (b : x.live ⊆ D) :
    ∃ y L, Course X D x J y L := by
  induction J generalizing x with
  | nil => exact ⟨_,_,.endAt g b⟩
  | cons u J ih =>
    obtain ⟨a,d⟩ := m _ List.mem_cons_self
    obtain ⟨y,L,v⟩ := advanced g a d
    have p := v.test.feed g
    have t := union_subset_union p.ext.sub (Subset.refl D)
    obtain ⟨z,M,q⟩ := ih p.good (fun h s => (m h (.tail _ s)).imp
      (fun a => t a) (fun d => t d)) (p.ext.live.trans b)
    exact ⟨_,_,.step g b v q⟩

variable (t₀ : Course X D x J y L)
include t₀

theorem Course.script : Script X D x J y L := by
  induction t₀ with
  | endAt g _ => exact ⟨.endAt g,.refl _ _,by simp [Licensed]⟩
  | step g b v _ ih =>
    obtain ⟨e,t⟩ := v.test.growth b
    exact ⟨.step (v.test.feed g) ih.trace,e.trans ih.grow,
      ((t.ext ih.grow.ext).raise _).add ih.logs⟩

theorem Course.start : Good X x ∧ x.live ⊆ D := by
  cases t₀ with
  | endAt g b | step g b => exact ⟨g,b⟩
theorem Course.done : Good X y := t₀.script.trace.change.2
theorem Course.ext : Extends x y := t₀.script.grow.ext
theorem Course.sub : y.lead ⊆ x.lead := by
  induction t₀ with
  | endAt => exact Subset.refl _
  | step _ _ v _ ih => exact ih.trans v.test.lead

theorem Course.append (u : Course X D y J₁ z M) : Course X D x (J++J₁) z (L++M) := by
  induction t₀ with
  | endAt => exact u
  | step g b v _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .step g b v (ih u)

omit t₀ in
theorem Course.cut (q : Course X D x (J₁++J₂) z L) :
    ∃ y M H, Course X D x J₁ y M ∧ Course X D y J₂ z H ∧ L = M ++ H := by
  induction J₁ generalizing x L with
  | nil => exact ⟨_,_,_,.endAt q.start.1 q.start.2,q,rfl⟩
  | cons u J₁ ih =>
    rw [List.cons_append] at q
    cases q with
    | step g b v d =>
      obtain ⟨y,M,H,p,t,rfl⟩ := ih d
      exact ⟨_,_,_,.step g b v p,t,(List.append_assoc ..).symm⟩

omit t₀ in
theorem Course.test (q : Course X D x (J₁ ++ (i,j)::J₂) z L) :
    ∃ y w M N H, Course X D x J₁ y M ∧ Advanced X D y i j w N ∧
      Course X D w J₂ z H ∧ L = M ++ (raises {i} N ++ H) := by
  obtain ⟨y,M,H,p,t,rfl⟩ := q.cut
  cases t with
  | step g b v d => exact ⟨_,_,_,_,_,p,v,d,rfl⟩

theorem Course.absent (a : ∀ u ∈ J, u.1 < k ∧ u.2 < k)
    (d : Dormant k x) : Dormant k y ∧ Separate k L := by
  induction t₀ with
  | endAt => exact ⟨d,by simp [Separate]⟩
  | step _ _ v _ ih =>
    obtain ⟨l,r⟩ := a _ List.mem_cons_self
    obtain ⟨h,t⟩ := v.asleep _ l.ne' r.ne' d
    obtain ⟨u,w⟩ := ih (fun _ m => a _ (.tail _ m)) h
    exact ⟨u,(t.raise _).add w⟩

theorem Course.reserved (p : i ∈ x.lead) (m : ceiling X ≤ i)
    (a : ∀ u ∈ J, u.1 < i ∧ u.2 < i) (h : Alone x i θ) (r : Listens x y θ) :
    i ∈ y.lead ∧ Stops θ L := by
  induction t₀ with
  | endAt => exact ⟨p,by simp [Stops]⟩
  | step g _ v q ih =>
    obtain ⟨l,u⟩ := a _ List.mem_cons_self
    have t := ((g.all _).trans_lt l).ne
    have e := ((g.all _).trans_lt u).ne
    have d := v.test.stays p m t e g
    have z := (v.test.feed g).ext
    have w := v.test.muted g m h (r.prefix q.ext) t e
    obtain ⟨c,b⟩ := ih d (fun _ m => a _ (.tail _ m))
      ⟨fun _ m => h.dedicated _ (z.live m),fun _ m => h.solo _ (v.test.lead m)⟩
      (r.suffix z)
    exact ⟨c,(w.raise _).add b⟩

end Sheet
end Symbol
end NR15.Root.Flag
