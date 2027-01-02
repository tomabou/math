import NR15.Root.ScannedRows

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

variable (u₀ : Scanned w K f a H)
    (d₀ : Front K owner ρ S (T ∪ U) Y₁ Y₀ H)
    (p₁ : Post K owner ρ T U Q₁ (Z.map Prod.fst) M₁)
    (apart : Disjoint T U) (pr : T ≠ univ)

include d₀ s₁ fill p₁ pr apart

theorem awake : OpenAt H f M₁ := by
  refine (d₀.seen _ fill).wake s₁ fill p₁.group.toBarrier subset_union_left pr ?_
  have q : (T ∪ U) \ T = U := by
    ext i
    rw [mem_sdiff,mem_union]
    exact ⟨fun ⟨d,g⟩ => d.resolve_left g,fun m =>
      ⟨.inr m,fun p => disjoint_left.mp apart p m⟩⟩
  rw [q]
  exact p₁.next

include u₀ b₀ s
theorem Scanned.next : Scanned w K f b (H ++ traces K (Z.map Prod.fst)) := by
  have next := awake s₁ fill d₀ p₁ apart pr
  have fwd (t) (m : t ∈ Z) := u₀.coordinate s b₀ next p₁.group m
  refine ⟨u₀.small.trans b₀.inc,?_,?_⟩
  · intro j m n
    by_cases q : j < a
    · obtain ⟨k,h,b,e⟩ := u₀.localize _ m q
      exact ⟨k,h,b.trans_le b₀.inc,e⟩
    have y : j ∈ Net.tags Z := by
      rw [b₀.tags]
      exact mem_Ico.mpr ⟨le_of_not_gt q,n⟩
    obtain ⟨t,w,rfl⟩ := Net.mem_tags.mp y
    exact fwd _ w
  intro e m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨k,h,b,e⟩ := u₀.available _ m
    exact ⟨k,h,b.trans_le b₀.inc,e⟩
  obtain ⟨_,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp u
  obtain ⟨k,h,d,e⟩ := fwd _ w
  exact ⟨k,h,d,by rw [e,b₀.row w]; rfl⟩

end NR15.Root.Booth
