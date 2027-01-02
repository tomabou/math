import NR15.Root.Parade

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

def Floored (w : Rack I F) :=
  ∀ i ∈ w.pegs, w.first i ∈ w.via ∧ w.first (w.first i) = w.first i

def Exposed (w : Rack I F) (K : Matrix I I F) (f : I → F) (a : ℕ) :=
  ∀ i ∈ w.pegs, a ≤ w.first i →
    (i ∈ w.named K f → Present (Symbol.normal (w.X K f)) (w.baseRow K f i)) ∧
    (w.root i ≠ i → i ∈ w.named K f)

theorem exposed_end (q : Floored w) : Exposed w K f w.width :=
  fun i m l => (l.not_gt (mem_Ico.mp (q _ m).1).2).elim

theorem Stretch.landing (q : Floored w) (d : Stretch w a b Z)
    (m : i ∈ w.pegs) (e : a ≤ w.first i) (l : w.first i < b) : w.first i = a := by
  have k : w.first i ∈ Net.tags Z := d.tags.symm ▸ mem_Ico.mpr ⟨e,l⟩
  obtain ⟨t,c,h⟩ := Net.mem_tags.mp k
  exact (q i m).2.symm.trans ((congrArg w.first h.symm).trans (d.first _ c))


include y in
theorem Parade.lower (m : i ∈ w.via) (q : a ≤ i) : a ≤ w.first i := by
  induction y with
  | done => exact (q.not_gt (mem_Ico.mp m).2).elim
  | @push a b l Q Z J T W d p _ z rest ih =>
    by_cases e : b ≤ i
    · exact d.block.inc.trans (ih e)
    have t : i ∈ Net.tags Z := d.block.tags.symm ▸ mem_Ico.mpr ⟨q,lt_of_not_ge e⟩
    obtain ⟨t,u,rfl⟩ := Net.mem_tags.mp t
    exact (d.block.first _ u).ge

variable (floor₀ : Floored w)
include s floor₀ s₁ fill u₀ d₀ y

theorem Parade.exposed : Exposed w K f a := by
  induction y generalizing H Y₁ Y₀ S with
  | done => exact exposed_end floor₀
  | @push a b l Q Z J T W d p _ z rest ih =>
    have k := d.lex.1.post s₁ d.cert z p
    have v : Exposed w K f b := by
      by_cases c : l.axes = univ
      · have t : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i m =>
          disjoint_left.mp z (c.symm ▸ mem_univ _) m
        rw [(rest.empty t).1]
        exact exposed_end floor₀
      exact ih (u₀.next s d.block s₁ fill d₀ k z c) (d₀.add s₁ k c z)
    intro i m t
    by_cases r : b ≤ w.first i
    · exact v _ m r
    have e := d.block.landing floor₀ m t (lt_of_not_ge r)
    refine ⟨u₀.visible e,fun h => ?_⟩
    have u := (s.starts _ m).2.2
    have bound : i < w.width := lt_of_not_ge (fun t => h (s.lone _ m t))
    have bnd : i < b := by
      by_contra! atLeast
      have sub := d.block.min
      have t := lt_of_not_ge r
      have mem : i ∈ w.via := mem_Ico.mpr ⟨by omega,bound⟩
      exact t.not_ge (rest.lower mem atLeast)
    have t₀ : i ∈ Net.tags Z := d.block.tags.symm ▸ mem_Ico.mpr ⟨by omega,bnd⟩
    obtain ⟨t₃,m₃,rfl⟩ := Net.mem_tags.mp t₀
    exact u₀.hidden s d.block s₁ fill d₀ k z d.twin m₃ h

end NR15.Root.Booth
