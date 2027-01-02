import NR15.Root.Instantiate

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

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {a₀ : I → F} {B₀ : ℕ → I → F}
  {W₀ : Stages I F}

def input (x : Sheet F) (v : ℕ → I → F) (a : I → F) : Columns F :=
  fun i => Function.update (x.cols i) 1 (a ⬝ᵥ v i)

variable (g : Issued X D x) (u₀ : Script X D x J y L)
  (b₀ : Backdrop R V X D x.named x.cols)
theorem translate_pair (h : ∀ i ∈ V, A i = B i) (p : Pair V A a b P) : Pair V B a b P :=
  ⟨p.two,fun x q => p.inject _ (fun j m => by rw [h j (mem_inter.mp m).2]; exact q _ m)⟩

theorem translate_run {J : List (Net.Trial I F)} {U : Option (Finset I)}
    (h : ∀ i ∈ V, A i = B i) (p : Net.Run R V A η J U) : Net.Run R V B η J U := by
  have t (i) (m : i ∈ V) := (h i m).symm
  induction p with
  | stop => exact .stop
  | fail q _ ih => exact .fail (fun ⟨_,m,b⟩ => q ⟨_,m,translate_pair t b⟩) ih
  | pass p => exact .pass ⟨p.sub,translate_pair h p.ok,fun _ q r => p.top _ q (translate_pair t r)⟩

include g u₀ b₀

theorem Script.backdrop (v : ℕ → I → F) (a : I → F) :
    Backdrop R V X D y.named (assigned x y v a) := by
  have t := u₀.trace.change.2
  have f := g.fits u₀.grow v a
  have w := u₀.grow.ext
  refine ⟨?_,b₀.past,b₀.shell,b₀.part,b₀.disj,b₀.sub.trans w.sub,?_,?_,?_⟩
  · intro i m j l p
    have q : i ∈ x.named ∪ D := (union_subset_union b₀.sub (Subset.refl D)) (b₀.part ▸ m)
    rw [g.initial u₀.grow v a q,Function.update_of_ne ((b₀.past _ m).trans_le p).ne']
    exact b₀.dag _ m _ l p
  · intro i m
    exact (f.agree t m).nodes.present (t.1.normal _ m)
  · intro i m j h l
    rw [(f _ m).2 _ (b₀.scene.lt (b₀.scene.left h)).ne']
    exact t.1.upper _ m _ h l
  intro i m j l p
  rw [g.initial u₀.grow v a (mem_union_right _ m),Function.update_of_ne p]
  exact b₀.lone _ m _ l p

omit g u₀ b₀ in
def Native (x : Sheet F) (v : ℕ → I → F) := ∀ i ∈ x.named, v (x.link i) = v i

theorem Script.beginning (v : ℕ → I → F) (a : I → F) (n : Native x v) :
    let A := assigned x y v a
    Registry (shell (X ∪ keep D A)) (X ∪ keep D A) X (keep D A) y.named A x.link := by
  let A := assigned x y v a
  have t := u₀.backdrop g b₀ v a
  have q := g.good.extended u₀.trace.change.2.1 u₀.grow.ext
  refine ⟨q.toHeads,t.scene,t.sub,t.normal,t.upper,?_⟩
  intro i m
  have e : A (x.link i) = A i := by
    by_cases h : i ∈ x.named
    · unfold A
      rw [g.initial u₀.grow v a (mem_union_left _ h),
        g.initial u₀.grow v a (mem_union_left _ (g.good.2.mem _ h)),g.copies _ h,n _ h]
    rw [g.good.1.untouched _ h]
  change ∃ t, Line _ _ (A (x.link i)) (A i) t
  rw [e]
  exact ⟨1,.refl _ _ _⟩

theorem Script.run (v : ℕ → I → F) (a : I → F) (n : Native x v) :
    let A := assigned x y v a
    Net.Run R V A η (J.map (Net.actual A η)) ((award A L).map (Net.support η)) := by
  let A := assigned x y v a
  have t := u₀.backdrop g b₀ v a
  exact u₀.trace.run t.pruning (fun _ m _ l => t.lone _ m _ (t.pruning.rows l))
    (Subset.refl _) (g.fits u₀.grow v a) (u₀.beginning g b₀ v a n) (by rw [g.live])

theorem Script.actual_run (m : Named x D J) (v : ℕ → I → F) (a : I → F) (n : Native x v) :
    Net.Run R V (input x v a) η (J.map (Net.actual (input x v a) η))
      ((award (assigned x y v a) L).map (Net.support η)) := by
  let A := assigned x y v a
  let C := input x v a
  have t (i) (h : i ∈ V) : A i = C i := g.initial u₀.grow v a
    ((union_subset_union b₀.sub (Subset.refl D)) (b₀.part ▸ h))
  have r := u₀.run (η:=η) g b₀ v a n
  have e : J.map (Net.actual A η) = J.map (Net.actual C η) := by
    apply List.map_congr_left
    intro p q
    exact congrArg₂ Prod.mk (g.initial u₀.grow v a (m p q).1)
      (congrArg (fun y => (y,η p.1)) (g.initial u₀.grow v a (m p q).2))
  change Net.Run R V A η (J.map (Net.actual A η)) _ at r
  rw [e] at r
  exact translate_run t r

end Sheet
end Symbol
end NR15.Root.Flag
