import NR15.Root.FitBlocks

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

variable {G₀ : Finset I} {e₀ : I → ℕ} {o₀ : Mem ℕ} {k₁ : I}
    {W : Sequence I F} {r₁ : Mem ℕ} {L₀ : Grid F}

variable {H₀ : Mem (Wires.Principal F)} {Z₀ : Wires.Flagged F}
    {q₀ : I → I → F} {z₁ : Wires.Formula F}

open DNS DNS.RangeCheck
variable {g₁ : DNS.Stack} {E₀ : Mem DNS.Stack}

variable {u₀ : Wires.Principal F} {q₁ : I → F}
open NR15.Flag.Ordered.TF (Priority)

variable {B₁ B₂ B₃ : Finset I} {P₀ : Net.Plan} {D₁ : Stages I F}
    {j₀ : I} {Y₀ : Sequence I F}
open Matrix Module

open NR15.DP
variable {A₁ : Columns F} {P₂ : Finset ℕ} {D₂ : ℕ → I → F}

variable {W₀ : Stages I F} {h₀ : Finset ℕ}
    {X₀ : List (Net.Token I F)} {Z₂ : Net.Deck I F}
    {u₂ : ℕ → ℕ}


theorem fit_plan (g : Triangle R V A₁) (z : Net.Schedule K V A₁ D₂ η R S J W₀)
    (a : Net.StackOK V A₁ D₂ η S Z₂) (b : Fit Z₂ η B₁)
    (c : Kept I F B₁ W₀) (m : FromPair R V A₁ J P₂) :
    Compact η P₂ := by
  induction z generalizing B₁ Z₂ with
  | endAt =>
    obtain ⟨_,h,_⟩ := m
    simp at h
  | @next U X p L M s _ ih =>
    cases c with
    | @next U₀ T _ _ d q h =>
      obtain ⟨u,m,P,t,w,rfl⟩ := m
      rcases List.mem_append.mp m with n|n
      · exact ih (a.advance s.toPacket) (fit_block b a s.toPacket d q) h ⟨u,n,P,t,w,rfl⟩
      obtain ⟨z,t₀,rfl⟩ := List.mem_map.mp n
      have y := Net.truncate g t s.init (s.stop _ t₀) (s.rear _ t₀) w
      obtain ⟨e,j,rfl⟩ := a.find _ y _ _ _ _ w ((s.column _ t₀).restrict y) ((s.pointer _ t₀).restrict y)
      obtain ⟨l,r⟩ := q _ (List.mem_map.mpr ⟨z,t₀,rfl⟩)
      rw [← s.value z t₀] at l r
      exact compact_add (b _ j).1 (fun v => s.notMem t₀ (y v)) (d.mono (b _ j).2 l) r

theorem print_width (p : Prepared K f W₀ x R V X D v η J)
    (z : Course X D x J y L) (w : Kept I F ∅ W₀)
    (m : e ∈ L) (a : LinearIndependent F (emitted (Sheet.sequence x y v η L))) :
    Compact η e.2 := by
  obtain ⟨g,t⟩ := award_token a m
  obtain ⟨d,_,_,b⟩ := p.plan g
  have u : Triangle R V (Sheet.input x v g) := by
    intro i m l q e
    unfold Sheet.input
    rw [Function.update_of_ne ((p.backdrop.past _ m).trans_le e).ne']
    exact p.backdrop.dag _ m _ q e
  exact fit_plan u b (Net.initial p.backdrop.zero p.backdrop.one p.fst p.snd)
    (fit_initial p.fst p.snd) w (from_trial p z t)

theorem output_volume (p : Prepared K f W₀ x R V X D v η J)
    (z : Course X D x J y L) (w : Kept I F ∅ W₀) (m : e ∈ L)
    (a : LinearIndependent F (emitted (Sheet.sequence x y v η L)))
    (t : Normal K owner univ f ρ (Sheet.sequence x y v η L))
    (o : Forested owner G₀) (c : Graded K χ Bool.not) :
    volume η e.2 ≤ 10 + 4 * darkQuota χ G₀ := by
  have d := print_width p z w m a
  have h : (route (compute x y v) e.1,Net.support η e.2) ∈ Sheet.sequence x y v η L :=
    List.mem_map.mpr ⟨e,m,rfl⟩
  have := hit_width t a h o c
  unfold Compact at d
  simp only at this
  omega

end NR15.Root.Loom
