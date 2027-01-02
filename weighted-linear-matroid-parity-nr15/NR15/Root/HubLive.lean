import NR15.Root.EntryBefore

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

def Outer (w : Rack I F) :=
  ∀ i ∈ w.via, w.width ≤ w.ptr i

theorem top (s : Framed w) : ceiling (w.X K f) ≤ w.width := by
  have z : (w.X K f).sup id ≤ w.width-1 := Finset.sup_le fun i m =>
    Nat.le_sub_one_of_lt (mem_Ico.mp (mem_inter.mp m).1).2
  have q := s.min
  unfold ceiling
  omega

include s
theorem auxiliary (m : i ∈ w.pegs) (hi : w.width ≤ i) :
    i ∈ (w.sheet K f).lead ∨ Dormant i (w.sheet K f) := by
  by_cases d : i ∈ w.named K f
  · exact .inl (mem_image.mpr ⟨i,d,(Rack.link d).trans (s.lone _ m hi)⟩)
  refine .inr ⟨fun l _ => ?_,mem_sdiff.mpr ⟨m,d⟩⟩
  change w.baseRow K f l i = 0
  by_contra n
  have q := s.min
  rcases Rack.support n with rfl|⟨m,_⟩
  · omega
  exact hi.not_gt (mem_Ico.mp m).2

include s₁ fill wnd stall proper away later members
theorem hub_live (m : t ∈ Z) : t.2 ∈ w.X K f := by
  have b := stall.block
  have h := b.transit m
  obtain ⟨S,Y,_,d⟩ := wnd.front
  have q := stall.lex.1.post s₁ stall.cert away later
  by_cases z : U = univ
  · have p : t.1 ∈ U₁.map (rowArm F j₀) := members ▸ (List.mem_map.mpr ⟨_,m,rfl⟩)
    obtain ⟨k,_,e⟩ := List.mem_map.mp p
    have y : w.vec t.2 = axis F j₀ := by rw [b.vector _ m,← e]; rfl
    exact mem_inter.mpr ⟨h,Rack.ordinary (j:=0) (s.inside h)
      (by rw [Rack.zero,y,dot_axis]; exact proper z)⟩
  obtain ⟨x,z,y⟩ := awake s₁ fill d q away z
  obtain rfl : x = axis F j₀ := z
  obtain ⟨g,a,u⟩ := wnd.seen.direct y
  have p : t.1 ∈ U₁.map (rowArm F j₀) :=
    members ▸ (List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨k,_,e⟩ := List.mem_map.mp p
  exact mem_inter.mpr ⟨h,u _ (s.inside h) (b.first _ m)
    (by rw [b.vector _ m,← e]; exact a)⟩

end NR15.Root.Booth
