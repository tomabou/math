import NR15.Root.HubLive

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

include s s₁ fill wnd stall proper away later members steps

theorem main_hub : a ∈ w.X K f := by
  obtain ⟨x,p⟩ := all_live s₁ stall.cert stall.lex.1
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp p
  have h := hub_live s s₁ fill wnd stall proper away later members m
  have g : w.root t.2 ∈ w.named K f := by
    rw [← Rack.link (mem_inter.mp h).2]
    exact s.heads.mem _ (mem_inter.mp h).2
  rw [steps _ m] at g
  have k := mem_Ico.mp (stall.block.index m)
  exact mem_inter.mpr ⟨mem_Ico.mpr ⟨stall.block.min,k.1.trans_lt
    (k.2.trans_le stall.block.end_)⟩,g⟩

theorem same_hub (m : t ∈ Z) :
    (w.sheet K f).link t.2 = (w.sheet K f).link a := by
  have h := hub_live s s₁ fill wnd stall proper away later members m
  have u := (mem_inter.mp h).2
  have p : (w.sheet K f).link t.2 = a := (Rack.link u).trans (steps _ m)
  exact ((s.heads.fixed _ u).symm.trans (congrArg (w.sheet K f).link p))

omit steps s₁ fill wnd proper away later members in
include par outer distinct in
theorem seen_before (z : Z = M ++ t :: N) :
    ∀ u ∈ J₁ ++ Net.inquire M w.ptr, u.1 < w.ptr t.2 ∧ u.2 < w.ptr t.2 := by
  have h : t ∈ Z := by simp [z]
  have t₁ := stall.block.transit h
  intro v m
  have small (k) (p : k ∈ w.via) (q : t.2 < k) : k < w.ptr t.2 ∧ w.ptr k < w.ptr t.2 :=
    ⟨(mem_Ico.mp p).2.trans_le (outer _ t₁),distinct _ h _ p q⟩
  rcases List.mem_append.mp m with x|x
  · obtain ⟨k,u⟩ := v
    obtain ⟨r,v,rfl⟩ := par.bound s x
    exact small _ v ((mem_Ico.mp (stall.block.index h)).2.trans_le r)
  obtain ⟨u,y,rfl⟩ := List.mem_map.mp x
  have a := stall.block.order
  rw [Net.sorted,z,List.pairwise_append] at a
  exact small _ (stall.block.transit (by rw [z]; exact List.mem_append_left _ y))
    (a.2.2 _ y _ List.mem_cons_self)

end NR15.Root.Booth
