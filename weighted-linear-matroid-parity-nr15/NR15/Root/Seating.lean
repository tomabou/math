import NR15.Root.Entire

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

include s s₁ y in
theorem Parade.complete (z : ∀ i ∈ w.pegs, g ⬝ᵥ w.vec i = 0) (m : k₀ ∈ T) : g k₀ = 0 := by
  induction y with
  | done => exact (notMem_empty _ m).elim
  | push d _ _ _ _ ih =>
    rcases mem_union.mp m with v|v
    · refine entire_bundle s₁ d.cert d.lex.1 ?_ v
      intro t p
      obtain ⟨u,q,rfl⟩ := List.mem_map.mp p
      have h := d.block.transit q
      rw [← d.block.vector _ q,← d.block.other _ q]
      exact ⟨z _ (s.inside h),z _ (s.pointer _ h)⟩
    exact ih v

open Submodule
variable (total : Parade w K owner ρ 2 univ J W)
include s s₁ total

theorem Parade.full : Sheet.Full (w.sheet K f) (w.D K f) w.vec := by
  unfold Sheet.Full
  rw [Rack.uses]
  intro y _
  by_contra t
  obtain ⟨φ,m,z⟩ := NR15.Flag.Ordered.outside t
  let g := (dotProductEquiv F I).symm φ
  have pr (x) : g ⬝ᵥ x = φ x := by
    rw [← dotProductEquiv_apply_apply]
    simp [g]
  have x : g = 0 := funext fun i => total.complete s s₁
    (fun j h => (pr _).trans (z _ (subset_span ⟨j,h,rfl⟩))) (mem_univ i)
  exact m (by rw [← pr,x,zero_dotProduct])

theorem Parade.nonempty (r : ∃ q, End univ f q) : (w.named K f).Nonempty := by
  by_contra c
  have z (i) (m : i ∈ w.pegs) : f ⬝ᵥ w.vec i = 0 :=
    by_contra fun t => c ⟨_,Rack.ordinary (j:=0) m (by rwa [Rack.zero])⟩
  obtain ⟨q,_,t⟩ := r
  have e : f = 0 := funext fun i => total.complete s s₁ z (mem_univ i)
  simp [e] at t

variable (floor₀ : Floored w)
include floor₀ fill

theorem Parade.ready : Exposed w K f 2 :=
  total.exposed s s₁ fill (start ..) (Front.initial ..) floor₀

theorem Parade.spotted : Spotted w K f :=
  fun i m => let q := Rack.peg m
    (total.ready s s₁ fill floor₀ _ q (s.starts _ q).1).1 m

theorem Parade.dedicated (m : i ∈ w.D K f) : w.root i = i := by
  have q := Rack.occ m
  exact by_contra fun t => (mem_sdiff.mp m).2 ((total.ready s s₁ fill floor₀ _ q
    (s.starts _ q).1).2 t)

theorem Parade.capacity (upper : (w.pegs.image w.root).card ≤ Fintype.card I) :
    (w.sheet K f).potential ≤ Fintype.card I := by
  have sub : (w.sheet K f).lead ⊆ w.named K f := by
    intro i m
    obtain ⟨j,t,rfl⟩ := mem_image.mp m
    exact s.heads.mem _ t
  have d : Disjoint (w.sheet K f).lead (w.D K f) :=
    disjoint_left.mpr fun _ m t => (mem_sdiff.mp t).2 (sub m)
  unfold Sheet.potential
  change (w.sheet K f).lead.card + (w.D K f).card ≤ _
  rw [← card_union_of_disjoint d]
  refine (card_le_card ?_).trans upper
  intro i m
  rcases mem_union.mp m with y|y
  · obtain ⟨j,t,rfl⟩ := mem_image.mp y
    exact mem_image.mpr ⟨_,Rack.peg t,(Rack.link t).symm⟩
  exact mem_image.mpr ⟨i,Rack.occ y,total.dedicated s s₁ fill floor₀ y⟩

end NR15.Root.Booth
