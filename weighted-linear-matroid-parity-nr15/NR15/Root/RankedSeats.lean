import NR15.Root.MainHub

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Booth
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Loom NR15.DP NR53.Skew Matrix Module
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {v : ℕ → I → F} {f g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {K : Matrix I I F} {owner : I → I} {ρ : I → ℕ} {G : Finset I} {e : I → ℕ}
    {X D V R : Finset ℕ} {S T Q U : Finset I}
    {J J₁ J₂ : Net.Plan} {B : Block I F} {W : Stages I F} {Y : Sequence I F}

variable {w : Rack I F}

variable (s : Framed w) (v₀ : Spotted w K f) (p₀ : Painted w K f χ price a)

variable {Z Z' : List (Net.Token I F)} {t t' : Net.Token I F}
    {H : PathList I F} {Y₀ : Cards I (PathList I F)} {Y₁ : Real I (PathList I F)}
    {Q₁ : Real I (Gate I F)} {M₁ : Set (I → F)}
open DNS.Spine

variable (b₀ : Stretch w a b Z)

variable {j₀ k₀ : I} {l₀ : Section I F} {U₁ : List I}
  (s₁ : Stars K owner) (fill : Saturated K owner f)

variable (y : Parade w K owner ρ a T J W)
    (u₀ : Scanned w K f a H) (d₀ : Front K owner ρ S T Y₁ Y₀ H)

variable (total : Parade w K owner ρ 2 univ J W)
    (floor₀ : Floored w) (upper : (w.pegs.image w.root).card ≤ Fintype.card I)
    (pin : ∃ q, End univ f q)
    {o : Mem ℕ} {Z₀ : Net.Deck I F}

variable (wnd : Watch w K owner ρ f a (U ∪ T) Z₀ H)
    (stall : Stall w K owner ρ a b (.second U j₀) Q₁ Z)
    (proper : U = univ → f j₀ ≠ 0) (away : Disjoint U T)
    (later : Later K ((Section.second U j₀ : Section I F).W) T)
    (par : Parade w K owner ρ b T J₁ W)
    (arms : Arms owner ρ U j₀ U₁) (members : Z.map Prod.fst = U₁.map (rowArm F j₀))

variable {M N : List (Net.Token I F)} {P P' : List I}
    (outer : Outer w)
    (steps : ∀ t ∈ Z, w.root t.2 = a)
    (distinct : ∀ t ∈ Z, ∀ i ∈ w.via, t.2 < i → w.ptr i < w.ptr t.2)

variable (z₁ : Z = M ++ t :: N)
    (pos : U₁ = P ++ k₀ :: P') (head : M.map Prod.fst = P.map (rowArm F j₀))
    (spot : t.1 = rowArm F j₀ k₀)
    (peers : ∀ i ∈ G, i ∈ U₁)

include peers in
theorem ranked_before {j : I} (m : Arms owner ρ U j₀ U₁) (p : U₁ = P ++ k₀ :: P')
    (q : j ∈ G) (d : ρ k₀ < ρ j) : j ∈ P := by
  have h := m.order
  have g := peers _ q
  rw [p,List.pairwise_append,List.pairwise_cons] at h
  rw [p,List.mem_append,List.mem_cons] at g
  exact g.resolve_right (fun r => r.elim (fun t => d.ne (congrArg ρ t.symm)) fun u => d.not_ge (h.2.1.1 j u).1)

include s v₀ s₁ fill wnd stall proper away later par arms z₁ pos head peers

theorem ranked_prior : ∀ j ∈ G, ρ k₀ < ρ j →
    Shut K owner f (w.sheet K f) w.vec w.label (w.R K f) (w.V K f)
      (J₁ ++ Net.inquire M w.ptr) j := by
  have qa : P ⊆ U₁ := by rw [pos]; exact List.subset_append_left _ _
  have qm : M.Sublist Z := by rw [z₁]; exact List.sublist_append_left _ _
  exact fun _ u d => stopped_before s v₀ s₁ fill wnd stall proper away later par arms
    P qm head qa (ranked_before peers arms pos u d)

omit peers in
include spot in
theorem ranked_here :
    Shut K owner f (w.sheet K f) w.vec w.label (w.R K f) (w.V K f)
      ((J₁ ++ Net.inquire M w.ptr) ++ [(t.2,w.ptr t.2)]) k₀ := by
  have qa : P ++ [k₀] ⊆ U₁ := by
    rw [pos,show P ++ k₀ :: P' = P ++ [k₀] ++ P' by simp]
    exact List.subset_append_left _ _
  have qm : (M ++ [t]).Sublist Z := by
    rw [z₁,show M ++ t :: N = M ++ [t] ++ N by simp]
    exact List.sublist_append_left _ _
  have q : (M++[t]).map Prod.fst = (P++[k₀]).map (rowArm F j₀) := by simp [head,spot]
  have z := stopped_before s v₀ s₁ fill wnd stall proper away later par arms
    (P++[k₀]) qm q qa (by simp : k₀ ∈ P++[k₀])
  simpa [Net.inquire] using z

end NR15.Root.Booth
