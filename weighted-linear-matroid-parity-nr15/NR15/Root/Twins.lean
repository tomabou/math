import NR15.Root.ScanNext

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

def Twin (owner : I → I) (T : Finset I) (Z : List (Net.Token I F)) (j : I) :=
  UnitStar owner j T ∧ (∃ k ∈ T, ∃ m ∈ T, k ≠ j ∧ m ≠ j ∧ k ≠ m) ∧
    ∀ t ∈ Z, t.1.1.1 = axis F j

variable (tw : ∀ t ∈ Z, w.root t.2 ≠ t.2 → ∃ j, Twin owner T Z j)
include u₀ b₀ s d₀ s₁ fill p₁ apart tw

theorem Scanned.hidden (m : t ∈ Z) (l : w.root t.2 ≠ t.2) : t.2 ∈ w.named K f := by
  obtain ⟨j,star,⟨k,_,e,_,g,d,ne⟩,b⟩ := tw t m l
  have h := s.inside (b₀.transit m)
  by_cases z : T = univ
  · have c : f j ≠ 0 := fun l => ne (sole s₁ fill (z ▸ star) l g d)
    exact Rack.ordinary (j:=0) h (by rwa [Rack.zero,b₀.vector _ m,b _ m,dot_axis])
  obtain ⟨x,n,r⟩ := awake s₁ fill d₀ p₁ apart z
  obtain ⟨a,k,y⟩ := u₀.direct r
  obtain ⟨_,p,_,c⟩ := p₁.group.copy _ _ n k _ (b₀.trace m)
  obtain ⟨_,p',rfl⟩ := List.mem_map.mp p
  obtain ⟨v,p'',rfl⟩ := List.mem_map.mp p'
  refine y t.2 h (b₀.first _ m) ?_
  rw [b₀.vector _ m,b _ m,← b _ p'']
  exact c

end NR15.Root.Booth
