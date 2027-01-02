import NR15.Mast.Layer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mast

open NR53 NR53.Skew NR53.Skew.Hubs NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold Matrix Finset
open NR53.Phys NR53.Front NR53.Phys.Bands NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Branched.Rescan.Period
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n r t : ℕ}
  {p s π : Fin n → ℤ} {h h' : Fin n → Pile F} {i j k : Fin n} {L S : Set (Fin n)}
  {d : Plate F n} {P : FamilyOut F (Fin n)} {a : Fin n → Fin n} {x : Cabinet F}
  {z : Roll.Layer F} {T : Fin n → FamilyOut F (Fin n)} {b₀ : Replace.Packet F} {e : ℕ}

open Roll
set_option maxHeartbeats 1200000 in
theorem traverse (c : Level.Sound n x) (o : Bound.Broad n x) (f : Covers z a p h S)
    (g : ∀ j ∈ S, Shelf s p h j (part a j) (T j))
    (w : ∀ j ∈ S, At x r h (part a j) j)
    (q : ∀ j ∈ S, Past h π p j (part a j)) (l : Roll.depth z < e) :
    ∃ xs, Written n b₀ (walk e z b₀).1 xs ∧ Plain xs := by
  induction e generalizing z a p h S T b₀ r with
  | zero => omega
  | succ e ih =>
    by_cases t : ∀ i, a i ∈ S → (h i).2.1 = 0
    · rw [Collect.done (f.quiet t)]
      exact ⟨[],.empty _ _,by simp [Plain]⟩
    obtain ⟨b,i,v,t₀,h₀⟩ := f.choose t
    have y := Collect.less i f.size ((f.head i v).trans h₀.symm)
      (by rw [(f.old i v).height];exact t₀)
    set j := a i
    have t₂ := w j v
    have t₃ := q j v
    cases g j v with
    | flat _ _ b' _ =>
      exact False.elim (t₀.ne' ((t₃ i rfl).1.head.mp (b' _ rfl)))
    | @high _ _ _ _ _ d t h₁ _ _ l₀ r₀ d₀ a₀ j₀ _ _ =>
      have u : AtHead z a p h S j d t := ⟨f,v,h₁,h₀,l₀,r₀,d₀⟩
      rw [Collect.step b]
      obtain ⟨xs,m₁,f₁⟩ := ih (b₀:=b₀) (u.inner a₀) j₀ (fun _ m => t₂.next c d₀ a₀ m)
        (fun _ w => t₃.previous d₀ a₀ l₀ r₀ w) (by omega)
      obtain ⟨ys,m₂,f₂⟩ := ih (b₀:=push z (walk e (kids z) b₀).1) u.rest
        (fun _ h => g _ h.1) (fun _ h => w _ h.1) (fun _ h => q _ h.1) (by omega)
      refine ⟨_,(m₁.raise u).join m₂,?_⟩
      intro v₀ m
      rcases List.mem_append.mp m with y|y
      · exact f₂ v₀ y
      rcases List.mem_cons.mp y with rfl|m
      · exact t₂.wide o d₀ u.fixed
      exact f₁ _ m


end NR15.Mast
