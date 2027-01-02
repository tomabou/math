import NR15.Root.Twins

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

/-- One validated block in the assembled table. -/
structure Stall (w : Rack I F) (K : Matrix I I F) (owner : I → I)
    (ρ : I → ℕ) (a b : ℕ) (l : Section I F)
    (Q : Real I (Gate I F)) (Z : List (Net.Token I F)) : Prop where
  block : Stretch w a b Z
  cert : l.Cert K owner
  lex : FirstClass K owner ρ l Q (Z.map Prod.fst)
  local_ : PrintedOn l.axes (Z.map Prod.fst)
  twin : ∀ t ∈ Z, w.root t.2 ≠ t.2 → ∃ j, Twin owner l.axes Z j

inductive Parade (w : Rack I F) (K : Matrix I I F) (owner : I → I)
    (ρ : I → ℕ) : ℕ → Finset I → Net.Plan → Stages I F → Prop where
  | done : Parade w K owner ρ w.width ∅ [] []
  | push {a b : ℕ} {l : Section I F} {Q : Real I (Gate I F)} {Z : List (Net.Token I F)}
      {J : Net.Plan} {T : Finset I} {W : Stages I F}
      (d : Stall w K owner ρ a b l Q Z)
      (later : Later K l.W T)
      (free : Useful K owner T l)
      (apart : Disjoint l.axes T)
      (rest : Parade w K owner ρ b T J W) :
      Parade w K owner ρ a (l.axes ∪ T) (J ++ Net.inquire Z w.ptr) ((Z.map Prod.fst)::W)

variable (y : Parade w K owner ρ a T J W)
include y

theorem Parade.empty (q : T = ∅) : a = w.width ∧ J = [] ∧ W = [] := by
  cases y with
  | done => exact ⟨rfl,rfl,rfl⟩
  | @push a b l Q Z J T W d =>
    have t := mem_union_left T d.cert.atPin
    rw [q] at t
    exact False.elim (notMem_empty _ t)

theorem Parade.blocked : Blocked T W := by
  induction y with
  | done => exact blocked_nil
  | push d _ _ z _ ih => exact ih.prepend d.local_ z

include s₁
theorem Parade.suite : Suite K owner ρ T W := by
  induction y with
  | done => exact .empty _ _ _
  | push d l u z _ ih => exact ih.prepend s₁ d.cert d.lex l u z

include s
theorem Parade.schedule (f g : I → F) :
    Net.Schedule K (w.V K f) (w.columns K f g) (w.driver K f g)
      w.label (w.R K f) (range a) J W := by
  induction y with
  | done => exact .endAt
  | push d l _ z _ ih =>
    have t := (d.lex.1.post s₁ d.cert z l).copies
    exact .next (d.block.panel s t f g) (d.block.union.symm ▸ ih)

omit s₁ in
theorem Parade.named (f : I → F) : Named (w.sheet K f) (w.D K f) J := by
  induction y with
  | done => simp [Named]
  | push d _ _ _ _ ih =>
    intro u m
    rcases List.mem_append.mp m with p|p
    · exact ih _ p
    exact d.block.named s _ p

omit s₁ in
theorem Parade.bound (m : (i,j) ∈ J) : a ≤ i ∧ i ∈ w.via ∧ j = w.ptr i := by
  induction y with
  | done => simp at m
  | push d _ _ _ _ ih =>
    rcases List.mem_append.mp m with p|p
    · exact ⟨d.block.inc.trans (ih p).1,(ih p).2⟩
    obtain ⟨t,u,z⟩ := List.mem_map.mp p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact ⟨(mem_Ico.mp (d.block.index u)).1,d.block.transit u,rfl⟩

end NR15.Root.Booth
