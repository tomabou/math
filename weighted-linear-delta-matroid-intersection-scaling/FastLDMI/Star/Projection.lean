import FastLDMI.Star.Span

/-!
# Projection to a single component
-/
open Matrix LDMI Finset
open scoped Matrix Classical
namespace FastLDMI.Star.System
noncomputable section
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {S : System V F} {i j k : V} {u v : V → F}

def pr (S : System V F) (i : V) (v : V → F) (j : V) :=
  if S.Near i j then v j else 0

@[simp] theorem pr_same (S : System V F) (i : V) (v : V → F) : S.pr i v i = v i := by
  simp [pr,near_refl]

theorem Near.pr_eq (h : S.Near i j) (v : V → F) : S.pr i v j = v j :=
  if_pos h

theorem pr_out (h : ¬ S.Near i j) (v : V → F) : S.pr i v j = 0 := if_neg h

theorem Near.pr (h : S.Near i j) : S.pr i = S.pr j := by
  funext x k
  simp only [System.pr,h.left]

theorem pr_congr (h : ∀ j, S.Near i j → u j = v j) : S.pr i u = S.pr i v := by
  ext j
  by_cases g : S.Near i j
  · rw [g.pr_eq,g.pr_eq,h _ g]
  · rw [pr_out g,pr_out g]

theorem pr_test : S.pr i u = S.pr i v ↔ ∀ j, S.Near i j → u j = v j := by
  refine ⟨fun h j g => ?_,pr_congr⟩
  rw [← g.pr_eq u,h,g.pr_eq]

@[simp] theorem pr_zero (S : System V F) (i : V) : S.pr i 0 = 0 := by ext; simp [pr]
@[simp] theorem pr_pr (S : System V F) (i : V) (v : V → F) :
    S.pr i (S.pr i v) = S.pr i v := pr_congr fun _ h => h.pr_eq _

theorem pr_add (S : System V F) (i : V) (u v : V → F) :
    S.pr i (u+v) = S.pr i u + S.pr i v := by
  ext j; simp [pr]; split <;> simp

theorem pr_sub (S : System V F) (i : V) (u v : V → F) :
    S.pr i (u-v) = S.pr i u - S.pr i v := by
  ext j; simp [pr]; split <;> simp

theorem pr_smul (S : System V F) (i : V) (t : F) (u : V → F) :
    S.pr i (t • u) = t • S.pr i u := by
  ext j; simp [pr]

theorem pr_dot (S : System V F) (i : V) (u v : V → F) :
    S.pr i u ⬝ᵥ v = u ⬝ᵥ S.pr i v := by
  apply sum_congr rfl
  intro j _
  simp only [pr]
  split <;> simp


theorem pr_J (S : System V F) (i j : V) (x : V → F) :
    S.pr i (J F S.hub j *ᵥ x) = if S.Near i j then J F S.hub j *ᵥ x else 0 := by
  ext k
  by_cases e : k = j
  · subst k; simp [pr,ite_apply]
  by_cases f : k = S.hub j
  · subst k; simp only [pr,← (S.near_hub j).right i]; split <;> rfl
  rw [J_vec]
  simp [pr,Ne.symm e,Ne.symm f,ite_apply]

theorem J_pr (S : System V F) (i j : V) (x : V → F) :
    J F S.hub j *ᵥ S.pr i x = S.pr i (J F S.hub j *ᵥ x) := by
  rw [pr_J,J_vec,J_vec]
  simp only [System.pr,← (S.near_hub j).right i]
  split <;> simp

theorem pr_sum {α : Type} (S : System V F) (i : V) (s : Finset α) (f : α → V → F) :
    S.pr i (∑ k ∈ s, f k) = ∑ k ∈ s, S.pr i (f k) := by
  ext j; simp only [pr,Finset.sum_apply]; split <;> simp

theorem L_pr (S : System V F) (i : V) (x : V → F) :
    S.L *ᵥ S.pr i x = S.pr i (S.L *ᵥ x) := by
  simp only [L,pencil_vec,pr_sum,pr_smul,J_pr]

theorem pr_r (S : System V F) (i j : V) :
    S.pr i (S.r j) = if S.Near i j then S.r j else 0 := S.pr_J _ _ _

theorem pr_mix (h : S.Near j k) (i : V) :
    S.pr i (S.mix j k) = if S.Near i j then S.mix j k else 0 := by
  rw [mix,pr_add,pr_J,pr_J,← h.right]
  split <;> simp

theorem Z.proj (h : S.Z v) (d : Parameters S) (i : V) : S.Z (S.pr i v) := by
  refine h.induction (P := fun u => S.Z (S.pr i u)) (by dsimp only at *; rw [pr_zero]; exact .zero S)
    (fun _ _ a b => by dsimp only at *; rw [pr_add]; exact a.add b)
    (fun t _ a => by dsimp only at *; rw [pr_smul]; exact a.smul t) ?_ ?_
  · intro j; rw [pr_r]; split; exact Z.first _ _; exact Z.zero _
  · intro j k
    by_cases g : S.Near j k
    · rw [pr_mix g]; split; exact Z.second _ _ _; exact Z.zero _
    obtain ⟨a,b,e⟩ := outside_term d g
    rw [e,pr_add,pr_smul,pr_smul,pr_r,pr_r]
    apply Z.add <;> apply Z.smul <;> split
    all_goals first | exact Z.first _ _ | exact Z.zero _

end
end FastLDMI.Star.System
